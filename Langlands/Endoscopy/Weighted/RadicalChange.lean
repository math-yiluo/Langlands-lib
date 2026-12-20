import Langlands.Endoscopy.Weighted.UnipotentPushforward
import Langlands.GroupScheme.Rational.PointDecomposition

/-! # Conjugation in the unipotent radical of a rational parabolic -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie
open scoped Langlands.Endoscopy.Weighted.RationalLie

namespace Langlands.Endoscopy.Weighted.Unramified

universe t

variable {F : Type t} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)

/-- The factor on the right of `z` in `n⁻¹ z n`. -/
def radicalChange (z : RationalPoint.levi χ) (n : RationalPoint.unipotent χ) :
    RationalPoint.unipotent χ :=
  (RationalPoint.leviConj χ z⁻¹ n)⁻¹ * n

/-- The image of the differential of the inclusion of the unipotent radical. -/
def radicalSpace [IsAffineHom G.X.hom] [IsAffine G.X.left]
    [IsAffineHom (Dynamic.Affine.unipotentScheme χ).X.hom] : Submodule F (RationalLie.Space G) :=
  LinearMap.range (Lie.targetMapLinear (Dynamic.Affine.unipotentHom χ) F)

local instance radicalTop [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [IsAffine G.X.left] : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X

local instance radicalMeasurable [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [IsAffine G.X.left] : MeasurableSpace (rationalPoints G) := borel _

/-- The group change of variables of Arthur §6, with a fixed Haar measure on
both sides. The derivative on the radical is `1 - Ad(z⁻¹)`. -/
def RadicalChangeStatement : Prop :=
  ∀ (F : Type t) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine G.X.left] [IsAffineHom G.X.hom] [Smooth G.X.hom]
    (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
    [IsAffineHom (Dynamic.Affine.unipotentScheme χ).X.hom]
    (z : RationalPoint.levi χ) (A : Module.End F (radicalSpace χ)),
    (∀ v, (A v : RationalLie.Space G) = (v : RationalLie.Space G) -
      (z : rationalPoints G)⁻¹ • (v : RationalLie.Space G)) →
    LinearMap.det A ≠ 0 → ∀ (du : Measure (RationalPoint.unipotent χ)) [du.IsHaarMeasure],
    Function.Bijective (radicalChange χ z) ∧
    du.map (radicalChange χ z) =
      ENNReal.ofReal ((LocalField.residueNormalizedAbsoluteValue F (LinearMap.det A))⁻¹) • du

end Langlands.Endoscopy.Weighted.Unramified
