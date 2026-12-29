import Langlands.Endoscopy.LieTrace.WeightedOrbital
import Langlands.Endoscopy.LieTrace.OrbitStages

/-! # Symmetric two-test orbital integrals with Arthur's weight -/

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

/-- The V.1 integrand on the stabilizer quotient. -/
def weightedPairIntegrand (X : Space G) (f f' : SchwartzBruhat (Space G))
    (p : LeftQuotient (torus G X) × LeftQuotient (torus G X)) : ℂ :=
  ActionOrbital.orbitFunction (rationalPoints G) X f.val p.1 *
    ActionOrbital.orbitFunction (rationalPoints G) X f'.val p.2 * quotientTwo A X p.1 p.2

/-- The regular two-test integral, using the stabilizer measure in each variable. -/
def regularWeightedPair {dg : Ambient G} (m : Measures G dg) (X : Space G) (hx : Regular G X)
    (f f' : SchwartzBruhat (Space G)) : ℂ :=
  (lieDiscriminantFactor F X : ℂ) ^ 2 *
    ∫ p, weightedPairIntegrand A X f f' p ∂(m X hx).ν.prod (m X hx).ν

/-- The representative formula for the integrand on the quotient by a smaller subgroup. -/
def weightedPairOn (X : Space G) (f f' : SchwartzBruhat (Space G))
    (S : Subgroup (rationalPoints G)) (p : LeftQuotient S × LeftQuotient S) : ℂ :=
  f (p.1.out⁻¹ • X) * f' (p.2.out⁻¹ • X) * arthurTwo A p.1.out p.2.out
end

/-- Symmetry and bilinearity, absolute convergence, descent to the smaller quotient
and the squared volume correction in the two-test integral. -/
def WeightedPairStatement : Prop :=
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
    (∀ g k, arthurTwo A g k = arthurTwo A k g) ∧
    (∀ f f', Integrable (weightedPairIntegrand A X f f') (ν.prod ν)) ∧
    (∀ f f', regularWeightedPair A m X hx f f' = regularWeightedPair A m X hx f' f) ∧
    (∃ B : SchwartzBruhat (Space G) →ₗ[ℂ] Module.Dual ℂ (SchwartzBruhat (Space G)),
      ∀ f f', B f f' = regularWeightedPair A m X hx f f') ∧
    ∀ {S : Subgroup (rationalPoints G)} (h : S ≤ torus G X) (n : OrbitMeasure dg.val S)
      (r : OrbitMeasure (m X hx).dh (S.subgroupOf (torus G X))),
      MeasurePreserving (Subgroup.subgroupOfEquivOfLe h) r.dh n.dh →
      IsCompact (Set.univ : Set (LeftQuotient (S.subgroupOf (torus G X)))) →
      ∀ f f', (∀ g k, weightedPairOn A X f f' S (Quotient.mk _ g, Quotient.mk _ k) =
        f (g⁻¹ • X) * f' (k⁻¹ • X) * arthurTwo A g k) ∧
      Integrable (weightedPairOn A X f f' S) (n.ν.prod n.ν) ∧
      (lieDiscriminantFactor F X : ℂ) ^ 2 * (∫ p, weightedPairOn A X f f' S p ∂n.ν.prod n.ν) =
        (r.ν.real Set.univ : ℂ) ^ 2 * regularWeightedPair A m X hx f f'

end Langlands.Endoscopy.LieTrace
