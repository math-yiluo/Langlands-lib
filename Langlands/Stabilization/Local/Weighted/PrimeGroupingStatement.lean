import Langlands.Stabilization.Local.Weighted.CorrectionProduct
import Langlands.TraceFormula.Local.ArthurWeighted

/-! # Prime coefficients of induced families and Arthur's uncorrected weights -/

noncomputable section
open CategoryTheory AlgebraicGeometry Classical
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted

open GroupScheme TraceFormula.Local Endoscopy.Weighted GMFamily
open scoped Endoscopy.SimultaneousTransfer.PointInstances

universe u w

/-- Sum the prime coefficients over the parabolics with a given Levi.
For compatible height projections this recovers the actual convex hull weights. -/
def PrimeGroupingLaws : Prop :=
  ∀ {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a : Submodule ℝ E),
    (IsRootSet R → IsLeviSpace R a →
      ∀ v, IsFamily R a v →
        PrimeWeights R a v (fun L => familyZeroValue R L.val (inducedFamily R L.val a v))) ∧
    (∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F] [CharZero F]
      {G M : GroupScheme (Spec (CommRingCat.of F))}
      [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
      [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
      {θ : G ≅ G} {τ : M ≅ M} [MeasurableSpace E] [BorelSpace E]
      {T : Type} [Fintype T] (X : ArthurData θ τ R a T)
      (g : rationalPoints G) (H : Finset E → a),
      (∃ z : a, ∀ P : parabolics R a, H P.val =
        z + Submodule.inclusion inf_le_left (X.A.height P g)) →
      (∀ L : leviSpaces R a, L.val ≠ a → ∃ z : L.val, ∀ S : parabolics R L.val,
        ∀ P ∈ parabolics R a, S.val ⊆ P →
          L.val.orthogonalProjectionOnto (H P : E) =
            z + Submodule.inclusion inf_le_left ((X.larger L).heights.height S g)) →
      IsFamily R a (heightFamily a H) ∧
        PrimeWeights R a (heightFamily a H) (fun L => (X.weight L g : ℂ)))

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.PrimeGroupingLaws
