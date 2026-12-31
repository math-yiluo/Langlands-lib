import Langlands.Endoscopy.LieTrace.CartanError
import Langlands.Endoscopy.LieTrace.CartanHeight

/-! # Exponential accuracy of finite combinations on a fixed Cartan -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis LieKernel MeasureTheory QuotientIntegration SimultaneousTransfer
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances
universe u v

/-- A uniformly bounded sum of coefficients and exact agreement on short
pairs suffice for an exponentially small error in the integrated Cartan term. -/
def CartanApproximationStatement : Prop :=
  OrbitalBoundStatement.{u} →
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom], IsConnectedReductive G →
    ∀ (x : Space G) (hx : Regular G x), ∃ ε : ℝ, 0 < ε ∧
    ∀ {ψ : UnitaryAdditiveCharacter F} (P : Kernel G ψ), CoherentMeasures G P.dg P.measures →
    ∀ (f g : SchwartzBruhat (Space G)) (dZ : Measure (Cartan G x)), dZ.IsAddHaarMeasure →
    let π := leftQuotientMap (torus G x)
    let ν := (P.measures x hx).ν
    let Q := LeftQuotient (torus G x) × LeftQuotient (torus G x)
    let J := fun W : Q → ℂ => fixedCartanPair x (torus G x) ν W f.val g.val
    ∀ (L : rationalPoints G → ℕ) (a : ℝ), 0 < a →
    (∀ z : Cartan G x, Regular G z.val → ∀ p : rationalPoints G,
      f (p⁻¹ • z.val) ≠ 0 ∨ g (p⁻¹ • z.val) ≠ 0 →
      ∃ p', π p' = π p ∧ (L p' : ℝ) ≤ a * logScale z.val) →
    ∀ (D : ℝ) (m : ℕ), 0 ≤ D → ∃ B : ℝ, 0 ≤ B ∧
    ∀ R : ℝ, 1 ≤ R → ∀ {I : Type v} [Fintype I] (C : I → ℂ) (W : I → Q → ℂ) (V : Q → ℂ),
    (∑ i, ‖C i‖) ≤ D → (∀ i, Measurable (W i)) → Measurable V →
    (∀ i p q, ‖W i (π p, π q)‖ ≤ D * R ^ m) →
    (∀ p q, ‖V (π p, π q)‖ ≤ D * (1 + L p + L q) ^ m) →
    (∀ p q, (L p : ℝ) ≤ a * R → (L q : ℝ) ≤ a * R →
      ∑ i, C i * W i (π p, π q) = V (π p, π q)) →
    (∀ z : Cartan G x, Regular G z.val →
      (∀ i, Integrable (fixedOrbitPair (torus G x) (W i) f.val g.val z.val) (ν.prod ν)) ∧
      Integrable (fixedOrbitPair (torus G x) V f.val g.val z.val) (ν.prod ν)) ∧
    (∀ i, Integrable (J (W i)) dZ) ∧ Integrable (J V) dZ ∧
    ‖(∑ i, C i * ∫ z, J (W i) z ∂dZ) - ∫ z, J V z ∂dZ‖ ≤ B * Real.exp (-(ε * R))

end Langlands.Endoscopy.LieTrace
