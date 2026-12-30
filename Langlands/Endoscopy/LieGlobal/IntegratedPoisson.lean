import Langlands.Endoscopy.LieGlobal.EllipticDescent

/-! # The integrated Lie algebra Poisson identity on the norm-one quotient -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.LieGlobal

open Global Global.AdelicGroupPoints Global.RankinSelbergGlobal GroupScheme

universe u

/-- Absolute convergence at each point, a uniform majorant, and
integrability of both the absolute and the complex sums. -/
def ThetaConverges {k : Type u} [Field k] [NumberField k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] (f : Additive (lieKernel G (Adeles k)) → ℂ) : Prop :=
  (∀ g : normOneSubgroup k G, Summable (fun X => ‖conjugateValue g.val⁻¹ f X‖)) ∧
  (∃ M : ℝ, ∀ z, lieThetaAbs f z ≤ M) ∧
  Integrable (lieThetaAbs f) (normOneRationalQuotientHaarMeasure k G) ∧
  Integrable (lieTheta f) (normOneRationalQuotientHaarMeasure k G)

/-- Poisson summation under the integral, with absolute convergence for
each test separately. -/
def IntegratedPoissonStatement : Prop :=
  ∀ {k : Type u} [Field k] [NumberField k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom], IsConnectedReductive G →
    ∀ {n : ℕ} (c : Lie.FiniteCoordinates G n) (B : RationalGL k n), IsInvariantGram c B →
    ∀ (ψ : AddChar (Adeles k) ℂ), IsStandardAdditiveCharacter k ψ →
    ∀ f, IsLieSchwartz c f → EllipticContributions f →
      EllipticContributions (lieFourier c B ψ f) →
      ThetaConverges f ∧ ThetaConverges (lieFourier c B ψ f) ∧
      (∫ z, lieTheta (lieFourier c B ψ f) z ∂normOneRationalQuotientHaarMeasure k G) =
        ∫ z, lieTheta f z ∂normOneRationalQuotientHaarMeasure k G

end Langlands.Endoscopy.LieGlobal
