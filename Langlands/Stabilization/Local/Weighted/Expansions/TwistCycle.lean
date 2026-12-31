import Langlands.Stabilization.Local.Weighted.Expansions.CyclicInduction

/-! # The primitive twist cycle and the action of the normalizer -/

namespace Langlands.Stabilization.Local.Weighted.Expansions

open CyclicOrbit

universe u v

/-- A generator of the character group of the finite quotient, written
on the original group. -/
def PrimitiveQuotientCharacter {H : Type u} [Group H] (K : Subgroup H) (κ : H →* ℂˣ) : Prop :=
  K ≤ κ.ker ∧ ∀ χ : H →* ℂˣ, K ≤ χ.ker → ∃ n : ℕ, κ ^ n = χ

/-- The primitive twists give a cyclic numbering. An operator over an
automorphism inducing the identity on the quotient acts by a shift
of this numbering, fixing either every coordinate or none. -/
def TwistCycleStatement : Prop :=
  ∀ {H : Type u} [Group H] (K : Subgroup H) [K.Normal] [K.FiniteIndex] [IsCyclic (H ⧸ K)],
    (∃ κ, PrimitiveQuotientCharacter K κ) ∧
    ∀ (κ : H →* ℂˣ), PrimitiveQuotientCharacter K κ →
    ∀ {V : Type v} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ H V}
      (C : Decomposition π), 0 < C.m → C.IsTwistOrbit K →
    ∃ s : Equiv.Perm (Fin C.m),
      (∀ j, Function.Bijective (fun i : Fin C.m => (s ^ i.val) j)) ∧
      (∀ (j k : Fin C.m) (n : ℕ), (s ^ n) j = k ↔
        Nonempty ((C.rep k).Equiv (Langlands.twist (κ ^ n) (C.rep j)))) ∧
      ∀ (B : V ≃ₗ[ℂ] V) (α : H ≃* H), (∀ x, α x * x⁻¹ ∈ K) →
        (∀ x v, B (π x v) = π (α x) (B v)) →
        ∃ r : Fin C.m, C.Transports B (s ^ r.val) ∧
          (∀ j, (s ^ r.val) j = j ↔ r.val = 0)

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.TwistCycleStatement
