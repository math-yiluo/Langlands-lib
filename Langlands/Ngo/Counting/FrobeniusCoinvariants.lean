import Langlands.Ngo.Counting.CyclicCocycle
import Mathlib.RepresentationTheory.Coinvariants
import Mathlib.Algebra.Module.Torsion.Basic

/-! # Local components and Galois coinvariants -/

namespace Langlands.Ngo.Counting

open GroupTheory Representation Multiplicative

universe u v w

/-- With components given by the inertia coinvariants, taking Frobenius
coinvariants on the group of points gives the full Galois coinvariants,
including the comparison of the two torsion groups. -/
def FrobeniusCoinvariantsStatement : Prop :=
  ∀ (Γ : Type u) [Group Γ] [TopologicalSpace Γ] (I : Subgroup Γ) (F : Γ),
    IsFrobeniusLift I F →
    ∀ (M : Type v) [AddCommGroup M] (ρ : Representation ℤ Γ M),
      (∀ m, IsLocallyConstant (fun g => ρ g m)) →
      let C := Multiplicative (Coinvariants (ρ.comp I.subtype))
      ∀ [Group.FG C] (sC : C ≃* C),
      (∀ m, sC (ofAdd (Coinvariants.mk (ρ.comp I.subtype) m)) =
        ofAdd (Coinvariants.mk (ρ.comp I.subtype) (ρ F m))) →
      ∀ (P : Type w) [CommGroup P] (s : P ≃* P) (q : P →* C),
        Function.Surjective q → (∀ p, q (s p) = sC (q p)) →
        (∀ k, q k = 1 → ∃ d, q d = 1 ∧ d * (s d)⁻¹ = k) →
        ∃! e : TwistCoinvariants s ≃* Multiplicative ρ.Coinvariants,
          (∀ p m, q p = ofAdd (Coinvariants.mk (ρ.comp I.subtype) m) →
            e (twistClass s p) = ofAdd (Coinvariants.mk ρ m)) ∧
          ∃ et : CommGroup.torsion (TwistCoinvariants s) ≃*
              Multiplicative ↥(Submodule.torsion ℤ ρ.Coinvariants),
            ∀ x, ofAdd (et x).toAdd.val = e x.val

end Langlands.Ngo.Counting
