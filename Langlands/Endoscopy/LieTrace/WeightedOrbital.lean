import Langlands.Endoscopy.LieTrace.ArthurWeights
import Langlands.Endoscopy.LieKernel.Analysis

/-! # Regular weighted Lie algebra orbital integrals -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis LieKernel MeasureTheory QuotientIntegration SimultaneousTransfer
open Langlands.TraceFormula.Local
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances
universe u w

section
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  [IsAffineHom M.X.hom] [LocallyOfFiniteType M.X.hom]
  {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Finset E} {a : Submodule ℝ E}
  (A : ArthurHeights (Iso.refl G) (Iso.refl M) R a)

/-- The full rational stabilizer of the Lie algebra element lies in the indicated Levi. -/
def StabilizerInLevi (X : Space G) : Prop :=
  ∀ t : torus G X, ∃ m : rationalPoints M, (A.parabolic A.base).chart.i m = t.val

/-- The one-variable weight evaluated at a quotient representative. -/
def quotientOne (X : Space G) (q : LeftQuotient (torus G X)) : ℂ :=
  arthurOne A q.out

/-- The two-variable weight evaluated at quotient representatives. -/
def quotientTwo (X : Space G) (q r : LeftQuotient (torus G X)) : ℂ :=
  arthurTwo A q.out r.out

/-- The regular weighted orbital integral with the same Haar and discriminant
normalizations as `LieKernel.Kernel.J`. Used under `StabilizerInLevi A X`. -/
def weightedJ {dg : Ambient G} (m : Measures G dg) (X : Space G) (hx : Regular G X)
    (f : SchwartzBruhat (Space G)) : ℂ :=
  (lieDiscriminantFactor F X : ℂ) *
    ∫ q, ActionOrbital.orbitFunction (rationalPoints G) X f.val q * quotientOne A X q ∂(m X hx).ν
end

/-- Descent and absolute convergence on a regular orbit, including the
two-variable integrand, and linearity and support of the single integral. -/
def WeightedOrbitalStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    [IsAffineHom M.X.hom] [LocallyOfFiniteType M.X.hom]
    {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : Finset E} {a : Submodule ℝ E}
    (A : ArthurHeights (Iso.refl G) (Iso.refl M) R a)
    {dg : Ambient G} (m : Measures G dg) (X : Space G) (hx : Regular G X),
    IsConnectedReductive G → StabilizerInLevi A X →
    let ν := (m X hx).ν
    let φ := fun f : SchwartzBruhat (Space G) =>
      ActionOrbital.orbitFunction (rationalPoints G) X f.val
    (∀ g, quotientOne A X (Quotient.mk _ g) = arthurOne A g) ∧
    (∀ g h, quotientTwo A X (Quotient.mk _ g) (Quotient.mk _ h) = arthurTwo A g h) ∧
    Continuous (quotientOne A X) ∧ Continuous (Function.uncurry (quotientTwo A X)) ∧
    (∀ f, Integrable (fun q => φ f q * quotientOne A X q) ν) ∧
    (∀ f f', Integrable (fun p => φ f p.1 * φ f' p.2 * quotientTwo A X p.1 p.2) (ν.prod ν)) ∧
    ∃ D : Module.Dual ℂ (SchwartzBruhat (Space G)),
      (∀ f, D f = weightedJ A m X hx f) ∧
      ∀ f : SchwartzBruhat (Space G), (∀ g : rationalPoints G, f (g • X) = 0) → D f = 0

end Langlands.Endoscopy.LieTrace
