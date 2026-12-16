import Langlands.GaloisCohomology.FiniteField.GeometricEvaluation
import Langlands.GaloisCohomology.Field.Modules
import Langlands.GroupTheory.TwistCoinvariants

/-! # Evaluation of continuous cocycles in the group of twisted classes -/

namespace Langlands.ProfiniteCohomology

open Langlands.GroupTheory

universe u v w

/-- Regard the given multiplicative Galois module additively over the integers. -/
noncomputable abbrev twistModule (k : Type u) [Field k] (P : Type u) [CommGroup P]
    [MulDistribMulAction (Gal(AlgebraicClosure k/k)) P] :
    Rep.{u} (ULift.{u} ℤ) (Gal(AlgebraicClosure k/k)) :=
  Rep.of (Langlands.GaloisCohomology.intRepOfMonoidEnd
    (MulDistribMulAction.toMonoidEnd (Gal(AlgebraicClosure k/k)) P))

/-- Geometric Frobenius evaluation in multiplicative notation, including the
extension of characters along this evaluation to the full group of twisted
classes when there is a finitely generated quotient with Lang-surjective kernel. -/
def TwistEvaluationStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (P : Type u) [CommGroup P]
    [MulDistribMulAction (Gal(AlgebraicClosure k/k)) P] [IsSmoothRep (twistModule k P)],
    let γ := FiniteField.geometricFrobenius k (AlgebraicClosure k)
    let σ := MulDistribMulAction.toMulEquiv P γ
    ∃ e : Multiplicative (cohomology (twistModule k P) 1) ≃*
        CommGroup.torsion (TwistCoinvariants σ),
      (∀ z : cocycles (twistModule k P) 1,
        (e (Multiplicative.ofAdd ((cohomologyπ (twistModule k P) 1).hom z))).val =
          twistClass σ (Additive.toMul (cocycleFun (twistModule k P) z (fun _ => γ)))) ∧
      ∀ (B : Type v) [CommGroup B] [Group.FG B] (σB : B ≃* B) (c : P →* B),
        Function.Surjective c → (∀ h, c (σ h) = σB (c h)) →
        (∀ k, c k = 1 → ∃ h, c h = 1 ∧ h * (σ h)⁻¹ = k) →
        ∀ (D : Type w) [CommGroup D] (κ : Multiplicative (cohomology (twistModule k P) 1) →* D),
          ∃ χ : TwistCoinvariants σ →* D, IsOfFinOrder χ ∧ Finite χ.range ∧
            ∀ x, χ (e x).val = κ x

end Langlands.ProfiniteCohomology
