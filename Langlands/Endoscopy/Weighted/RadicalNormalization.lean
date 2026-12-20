import Langlands.Endoscopy.Weighted.RadicalChange
import Langlands.Endoscopy.Weighted.TwistedUnitIntegral
import Mathlib.LinearAlgebra.Dual.Defs

/-! # Discriminant and measure in the radical substitution -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie
open scoped Langlands.Endoscopy.Weighted.RationalLie

namespace Langlands.Endoscopy.Weighted.Unramified

universe t v w l

/-- The inverse semisimple action `T` on the radical commutes with the
inverse unipotent action `U`. The opposite radical is in dual coordinates. -/
def OppositeDeterminantStatement : Prop :=
  ∀ (F : Type t) [Field F] (V : Type v) [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (T : V ≃ₗ[F] V) (U : Module.End F V), Commute U T.toLinearMap → IsNilpotent (U - 1) →
    LinearMap.det (1 - T.toLinearMap) ≠ 0 →
    LinearMap.det (1 - U * T.toLinearMap) = LinearMap.det (1 - T.toLinearMap) ∧
    ∀ (L : Type l) [AddCommGroup L] [Module F L] [FiniteDimensional F L]
      (W : Type w) [AddCommGroup W] [Module F W] [FiniteDimensional F W]
      (e : (L × (V × Module.Dual F V)) ≃ₗ[F] W) (σ : W ≃ₗ[F] W),
      (∀ m x y, σ (e (m, x, y)) = e (m, T.symm x, T.dualMap y)) →
      ∀ [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F],
        twistedDiscriminantFactor F σ =
          Real.sqrt (LocalField.residueNormalizedAbsoluteValue F (LinearMap.det T.symm.toLinearMap)) *
          LocalField.residueNormalizedAbsoluteValue F (LinearMap.det (1 - U * T.toLinearMap))

attribute [local instance] radicalTop radicalMeasurable

/-- Insert a commuting unipotent factor and change variables at fixed orbit
parameter. The integrands may include the original and modified weights. -/
def RadicalIntegralStatement : Prop :=
  ∀ (F : Type t) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine G.X.left] [IsAffineHom G.X.hom] [Smooth G.X.hom]
    (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
    [IsAffineHom (Dynamic.Affine.unipotentScheme χ).X.hom]
    (a ξ : RationalPoint.levi χ) (T : radicalSpace χ ≃ₗ[F] radicalSpace χ)
    (U : Module.End F (radicalSpace χ)),
    Commute a ξ → IsNilpotent (U - 1) →
    LinearMap.det ((1 : Module.End F (radicalSpace χ)) - T.toLinearMap) ≠ 0 →
    (∀ v, (T v : RationalLie.Space G) = (a : rationalPoints G)⁻¹ • (v : RationalLie.Space G)) →
    (∀ v, (U v : RationalLie.Space G) = (ξ : rationalPoints G)⁻¹ • (v : RationalLie.Space G)) →
    ∀ (L : Submodule F (RationalLie.Space G))
      (e : (L × (radicalSpace χ × Module.Dual F (radicalSpace χ))) ≃ₗ[F] RationalLie.Space G),
      (∀ m x y, (a : rationalPoints G) • e (m, x, y) = e (m, T.symm x, T.dualMap y)) →
      ∀ (du : Measure (RationalPoint.unipotent χ)) [du.IsHaarMeasure]
        (f g : RationalPoint.unipotent χ → ℂ),
        (∀ᵐ n ∂du, f n = g (radicalChange χ (a * ξ) n)) →
        Integrable g du → Integrable f du ∧
        (twistedDiscriminantFactor F (RationalLie.conjugation G a).toLinearEquiv : ℂ) *
            (∫ n, f n ∂du) =
          (Real.sqrt (LocalField.residueNormalizedAbsoluteValue F
            (LinearMap.det T.symm.toLinearMap)) : ℂ) * (∫ n, g n ∂du)

def RadicalNormalizationStatement : Prop :=
  OppositeDeterminantStatement.{t,v,w,l} ∧ RadicalIntegralStatement.{t}

end Langlands.Endoscopy.Weighted.Unramified
