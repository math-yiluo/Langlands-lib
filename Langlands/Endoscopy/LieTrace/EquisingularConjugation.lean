import Langlands.Endoscopy.LieTrace.RegularConjugation
import Langlands.Endoscopy.LieTrace.EquisingularDisplacement
import Langlands.Endoscopy.LieTrace.EquisingularOrbital

/-! # Conjugation for equisingular Lie algebra orbits -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis LieKernel MeasureTheory QuotientIntegration SimultaneousTransfer LieParabolic
open Langlands.TraceFormula.Local GMFamily Classical
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances
universe u w

section
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G L M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  [IsAffineHom L.X.hom] [LocallyOfFiniteType L.X.hom]
  [IsAffineHom M.X.hom] [LocallyOfFiniteType M.X.hom]
  {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Finset E} {a : Submodule ℝ E}

/-- Compatibility of the elements, full rational stabilizers and measures
for the equisingular change of variables. -/
def CompatibleEquisingularOrbit (C : LeviCoordinates (Iso.refl G) (Iso.refl L))
    (X : Space G) (z : Space L) {dg : Ambient G} {dl : Ambient L}
    (m : OrbitMeasure dg.val (torus G X)) (n : OrbitMeasure dl.val (torus L z)) : Prop :=
  incl C z = X ∧ LieCentralizerInLevi C z ∧ C.chart.Iwasawa dg.val dl.val ∧
    ∃ e : torus L z ≃ₜ* torus G X, (∀ t, (e t).val = C.chart.i t.val) ∧
      MeasurePreserving e n.dh m.dh

/-- Parabolic transform normalized by the equisingular displacement measure. -/
def IsEquisingularFaceTransform (A : ArthurHeights (Iso.refl G) (Iso.refl M) R a) (Q : Finset E)
    (C : LeviCoordinates (Iso.refl G) (Iso.refl L))
    (T : rationalPoints G → SchwartzBruhat (Space G) →ₗ[ℂ] SchwartzBruhat (Space L)) : Prop :=
  IsParabolicTransform T ∧ UniformTestPeriods T ∧
    ∃ dN : Measure (radical C), dN.IsAddHaarMeasure ∧ EquisingularMatches C dN ∧
      ∀ g (f : SchwartzBruhat (Space G)) (y : Space L),
        let Φ := fun p : C.chart.K × radical C =>
          f.val (p.1.val⁻¹ • (incl C y + p.2.val)) * facePrime A Q C g p.1
        Integrable Φ (C.chart.dk.prod dN) ∧ T g f y = ∫ p, Φ p ∂C.chart.dk.prod dN

/-- A face contribution before descent, evaluated on the ambient orbit. -/
def equisingularFaceTerm (A : ArthurHeights (Iso.refl G) (Iso.refl M) R a)
    (X : Space G) (Q : Finset E) (g : rationalPoints G) (f : SchwartzBruhat (Space G))
    (q : LeftQuotient (torus G X)) : ℂ :=
  term X (fun r => orbitalFaceWeight A Q g r.out) f q
end

/-- Each proper face integral converges and descends to its Levi. Summing
these integrals gives the change under conjugation. -/
def EquisingularConjugationStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    [IsAffineHom M.X.hom] [LocallyOfFiniteType M.X.hom]
    {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : Finset E} {a : Submodule ℝ E}
    (A : ArthurHeights (Iso.refl G) (Iso.refl M) R a), Pairing G →
    ∀ (L : ProperFace R a → GroupScheme (Spec (CommRingCat.of F)))
      [∀ q, IsAffineHom (L q).X.hom] [∀ q, LocallyOfFiniteType (L q).X.hom]
      (C : ∀ q, LeviCoordinates (Iso.refl G) (Iso.refl (L q)))
      (B : ∀ q, ArthurHeights (Iso.refl (L q)) (Iso.refl M) (leviRoots R q.val) a),
    (∀ q, ∃ p, RefinesFace A q.val (C q) (B q) p) →
    ∃ T : ∀ q, rationalPoints G → SchwartzBruhat (Space G) →ₗ[ℂ] SchwartzBruhat (Space (L q)),
      (∀ q, IsEquisingularFaceTransform A q.val (C q) (T q)) ∧
      ∀ (X : Space G) (z : ∀ q, Space (L q)) {dg : Ambient G} {dl : ∀ q, Ambient (L q)}
        (m : OrbitMeasure dg.val (torus G X)) (n : ∀ q, OrbitMeasure (dl q).val (torus (L q) (z q))),
        StabilizerInLevi A X → (∀ q, CompatibleEquisingularOrbit (C q) X (z q) m (n q)) →
        (∀ f, Integrable (equisingularDensity A X f) m.ν) →
        (∀ q f, Integrable (equisingularDensity (B q) (z q) f) (n q).ν) →
        ∀ (g : rationalPoints G) (f f' : SchwartzBruhat (Space G)), (∀ y, f' (g • y) = f y) →
          (∀ q : ProperFace R a, Integrable (equisingularFaceTerm A X q.val g f) m.ν ∧
            orbitalFactor X * (∫ r, equisingularFaceTerm A X q.val g f r ∂m.ν) =
              equisingularLieJ (B q) (z q) (n q) (T q g f)) ∧
          equisingularLieJ A X m f' = equisingularLieJ A X m f +
            ∑ q, equisingularLieJ (B q) (z q) (n q) (T q g f)

end Langlands.Endoscopy.LieTrace
