import Langlands.Endoscopy.Weighted.TriangularOrbit
import Langlands.GroupScheme.Dynamic.AffineRepresentability
import Langlands.AlgebraicGeometry.PointTopology.RationalPointGroups
import Langlands.LocalField.ResidueNormalization
import Mathlib.MeasureTheory.Group.ModularCharacter

/-! # The rational parabolic action on the orbit filtration -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology Langlands.LocalField
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie
open scoped Langlands.Endoscopy.Weighted.RationalLie

namespace Langlands.Endoscopy.Weighted.Unramified

universe t

/-- The dynamic parabolic has tangent space the nonnegative step, acts on
all the steps, and has modulus given by the determinant on its tangent
space. The linear maps are taken in the direction of right conjugation. -/
def RaoParabolicStatement : Prop :=
  ∀ {F : Type t} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [IsAffineHom G.X.hom] [Smooth G.X.hom]
    (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
    [IsAffineHom (Dynamic.Affine.parabolicScheme χ).X.hom],
    let W := RationalLie.weightsFrom χ
    let Q := (Dynamic.parabolic χ).rationalPoints
    letI : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
    letI : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
    letI : LocallyCompactSpace (rationalPoints G) := rationalPoint_locallyCompactSpace F G
    LinearMap.range (Lie.targetMapLinear (Dynamic.Affine.parabolicHom χ) F) = W 0 ∧
    ∃ hQ : IsClosed (Q : Set (rationalPoints G)),
      letI : LocallyCompactSpace Q := hQ.locallyCompactSpace
      ∀ q : Q, (∀ n : ℤ, (fun a => q.val⁻¹ • a) '' (W n : Set (RationalLie.Space G)) = W n) ∧
        ∃ S : W 0 ≃ₗ[F] W 0, (∀ a, (S a).val = q.val⁻¹ • a.val) ∧
          (Measure.modularCharacter q : ℝ) =
            (residueNormalizedAbsoluteValue F (LinearMap.det S.toLinearMap))⁻¹

end Langlands.Endoscopy.Weighted.Unramified
