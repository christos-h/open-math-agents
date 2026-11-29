import OMAStatements.S_mo_187699
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_187699.main := by
  intro p hp
  refine ⟨fun d hd => (Nat.dvd_prime hp).1 hd, fun a b => ⟨fun h => ?_, ?_⟩⟩
  · have hp2 := hp.two_le
    rcases Nat.lt_or_ge b 1 with hb | hb
    · left
      have hb0 : b = 0 := by omega
      subst hb0
      exact ⟨by omega, rfl⟩
    · right
      have hb1 : b = 1 := by
        by_contra hne
        have h2 : 2 ≤ b := by omega
        have h3 : p * 2 ≤ p * b := Nat.mul_le_mul_left p h2
        linarith
      subst hb1
      exact ⟨by omega, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
