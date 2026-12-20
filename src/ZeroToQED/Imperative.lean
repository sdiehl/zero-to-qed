import Std.WP

namespace Imperative

open Std.WP

set_option experimental.vcgen true

-- ANCHOR: straight_line
def addOne (n : Nat) : Id Nat := do pure (n + 1)

def twice (n : Nat) : Id Nat := do
  let a ← addOne n
  let b ← addOne a
  return b

theorem twice_spec (n : Nat) : ⦃True⦄ twice n ⦃fun r => r = n + 2⦄ := by
  vcgen [twice, addOne]
-- ANCHOR_END: straight_line

-- ANCHOR: loop
def sumList (xs : List Nat) : Id Nat := do
  let mut acc := 0
  for x in xs do
    acc := acc + x
  return acc

theorem sumList_spec (xs : List Nat) : ⦃True⦄ sumList xs ⦃fun r => r = xs.sum⦄ := by
  vcgen [sumList] invariants
    · fun pref _ acc => acc = pref.sum
  with finish
-- ANCHOR_END: loop

-- ANCHOR: state
def countAll (xs : List Nat) : StateM Nat Unit := do
  for _ in xs do
    modify (· + 1)

theorem countAll_spec (xs : List Nat) (n : Nat) :
    ⦃fun s => s = n⦄ countAll xs ⦃fun _ s => s = n + xs.length⦄ := by
  vcgen [countAll] invariants
    · fun pref _ _ s => s = n + pref.length
  with finish
-- ANCHOR_END: state

end Imperative
