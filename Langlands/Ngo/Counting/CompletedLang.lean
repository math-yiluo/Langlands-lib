import Langlands.BaseChange.Unitary.LangIntegralPointsStatement
import Langlands.Galois.FiniteField.Frobenius
import Langlands.Galois.Local.SeparableUnramifiedCompletedValuation
import Langlands.GroupScheme.IntegralModel.ValuedIntegralPointDescent

/-! The integral Lang equations for geometric Frobenius over the completed field. -/

noncomputable section
namespace Langlands.Ngo.Counting

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme GaloisPointComparison
open scoped _root_.CategoryTheory.MonObj
open LocalGalois.Separable LocalGalois.Separable.UnramifiedCompletion
open ValuativeRel BaseChange.Unitary

universe u

/-- Every lift of geometric Frobenius acts by inverse arithmetic Frobenius on
the completion. For smooth affine models with connected special fibre the
integral subgroup admits Lang solutions for every positive power. -/
def CompletedLangStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (Fr : Gal(SeparableClosure F/F)),
    LocalGalois.SepClosed.absoluteResidueHom F (SeparableClosure F) Fr =
      Galois.FiniteField.geometricFrobenius 𝓀[F] →
    let L := CompletedField F
    let τ := completedFieldAut F (Fr.restrictNormal (inertiaFixedField F))
    τ = (completedFieldArithmeticFrobenius F)⁻¹ ∧
    ∀ {G : GroupScheme (Spec (CommRingCat.of F))} (M : IntegralModel ↥𝒪[F] F G)
      [Smooth M.group.X.hom] [ConnectedSpace (integralSpecialFibre F M.group).X.left]
      (n : ℕ), 0 < n →
      ∀ a ∈ (M.baseChangeValued L).integralPoints,
        ∃ b ∈ (M.baseChangeValued L).integralPoints,
          a * (rationalConjugate F L G τ)^[n] b = b

end Langlands.Ngo.Counting
