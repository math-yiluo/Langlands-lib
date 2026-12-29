import Langlands.Endoscopy.Weighted.RaoParabolic

/-! # The real parabolic modulus on the cocharacter filtration -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology Langlands.Endoscopy.Weighted
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie
open scoped Langlands.Endoscopy.Weighted.RationalLie

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- The real dynamic parabolic preserves the filtration. Its modulus is
computed by the determinant of the inverse adjoint action on step zero. -/
def RealRaoParabolicStatement
    {G : GroupScheme (Spec (CommRingCat.of ℝ))} [IsAffine G.X.left]
    [IsAffineHom G.X.hom] [Smooth G.X.hom]
    (χ : (Gm (Spec (CommRingCat.of ℝ))).toGrp ⟶ G)
    [IsAffineHom (Dynamic.Affine.parabolicScheme χ).X.hom] : Prop :=
  let W := RationalLie.weightsFrom χ
  let Q := (Dynamic.parabolic χ).rationalPoints
  letI := rationalPointTopology ℝ G.X
  letI := rationalPoint_isTopologicalGroup ℝ G
  letI := rationalPoint_locallyCompactSpace ℝ G
  LinearMap.range (Lie.targetMapLinear (Dynamic.Affine.parabolicHom χ) ℝ) = W 0 ∧
    ∃ hQ : IsClosed (Q : Set (rationalPoints G)),
      letI : LocallyCompactSpace Q := hQ.locallyCompactSpace
      ∀ q : Q, (∀ n : ℤ, (fun a => q.val⁻¹ • a) '' (W n : Set (RationalLie.Space G)) = W n) ∧
        ∃ R : W 0 ≃ₗ[ℝ] W 0, (∀ a, (R a).val = q.val⁻¹ • a.val) ∧
          (Measure.modularCharacter q : ℝ) = |LinearMap.det R.toLinearMap|⁻¹

#check RealRaoParabolicStatement

end Langlands.Stabilization.Local.WeightedReal
