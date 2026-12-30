import Langlands.Endoscopy.LieKernel.Analysis

/-! # Dilation of a doubly weighted integral on a fixed Cartan -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis LieKernel MeasureTheory QuotientIntegration Classical
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances
universe u

section
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom]

/-- The full discriminant times a function of the Lie algebra element, extended
by zero from the regular part of a fixed Cartan. -/
def cartanDensity (x : Space G) (H : Space G → ℂ) (z : Cartan G x) : ℂ :=
  if Regular G z.val then
    (LocalField.residueNormalizedAbsoluteValue F (lieDiscriminant F z.val) : ℂ) * H z.val
  else 0

/-- Both orbit tests in the fixed quotient by `S`, with a weight independent of `X`.
Use `S ≤ torus G x` when restricting to the regular points of `Cartan G x`. -/
def fixedOrbitPair (S : Subgroup (rationalPoints G))
    (W : LeftQuotient S × LeftQuotient S → ℂ) (f g : Space G → ℂ) (X : Space G)
    (p : LeftQuotient S × LeftQuotient S) : ℂ :=
  f (p.1.out⁻¹ • X) * g (p.2.out⁻¹ • X) * W p

/-- The two-test term with any fixed quotient measure and weight. -/
def fixedCartanPair (x : Space G) (S : Subgroup (rationalPoints G)) (ν : Measure (LeftQuotient S))
    (W : LeftQuotient S × LeftQuotient S → ℂ) (f g : Space G → ℂ) : Cartan G x → ℂ :=
  cartanDensity x (fun X => ∫ p, fixedOrbitPair S W f g X p ∂ν.prod ν)
end

/-- Scaling both tests by the inverse unit multiplies the integral by the
absolute value of that unit to the dimension of the entire Lie algebra. -/
def CartanDilationStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom], IsConnectedReductive G →
    ∀ x : Space G, Regular G x → ∀ dZ : Measure (Cartan G x), dZ.IsAddHaarMeasure →
    ∀ S : Subgroup (rationalPoints G), S ≤ torus G x → ∀ (ν : Measure (LeftQuotient S))
      (W : LeftQuotient S × LeftQuotient S → ℂ) (f g : Space G → ℂ),
      (∀ z : Cartan G x, Regular G z.val → ∀ p q : rationalPoints G,
        fixedOrbitPair S W f g z.val (Quotient.mk _ p, Quotient.mk _ q) =
          f (p⁻¹ • z.val) * g (q⁻¹ • z.val) * W (Quotient.mk _ p, Quotient.mk _ q)) ∧
      ∀ s : Fˣ,
        let J := fixedCartanPair x S ν W f g
        let J' := fixedCartanPair x S ν W (fun X => f (s⁻¹ • X)) (fun X => g (s⁻¹ • X))
        (Integrable J dZ → Integrable J' dZ) ∧
        (∫ z, J' z ∂dZ) = (LocalField.residueNormalizedAbsoluteValue F (s : F) : ℂ) ^
          Module.finrank F (Space G) * ∫ z, J z ∂dZ

end Langlands.Endoscopy.LieTrace
