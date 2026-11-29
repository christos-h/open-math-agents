import OMAStatements.S_mo_250671
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_250671.main := by
  intro a b c
  have h4 : (4 : ZMod 4) = 0 := by decide
  have hsq : ∀ y : ZMod 4, y ^ 2 = 0 ∨ y ^ 2 = 1 := by decide
  have e : ((b ^ 2 - 4 * a * c : ℤ) : ZMod 4) = (b : ZMod 4) ^ 2 := by
    push_cast
    rw [h4]
    ring
  rw [e]
  exact hsq _
