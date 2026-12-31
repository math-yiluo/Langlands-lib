import Langlands.Endoscopy.LieTrace.ParabolicDescent
import Langlands.Endoscopy.LieTrace.FaceCoordinates

/-! # Conjugation of regular weighted Lie algebra orbital integrals -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis LieKernel MeasureTheory QuotientIntegration SimultaneousTransfer LieParabolic
open Langlands.TraceFormula.Local GMFamily Classical
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances
universe u w

/-- The nonempty faces parametrize the proper parabolic terms. -/
abbrev ProperFace {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (R : Finset E) (a : Submodule ℝ E) := ↥((faces R a).erase ∅)

section
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G L M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  [IsAffineHom L.X.hom] [LocallyOfFiniteType L.X.hom]
  [IsAffineHom M.X.hom] [LocallyOfFiniteType M.X.hom]
  {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Finset E} {a : Submodule ℝ E}

/-- The two representatives agree under the Levi inclusion. Measures agree
both in Iwasawa coordinates and on the full rational stabilizers. -/
def CompatibleFaceOrbit (C : LeviCoordinates (Iso.refl G) (Iso.refl L))
    {dg : Ambient G} {dl : Ambient L} (m : Measures G dg) (n : Measures L dl)
    (X : Space G) (hx : Regular G X) (z : Space L) (hz : Regular L z) : Prop :=
  incl C z = X ∧ C.chart.Iwasawa dg.val dl.val ∧
    ∃ e : torus L z ≃ₜ* torus G X, (∀ t, (e t).val = C.chart.i t.val) ∧
      MeasurePreserving e (n z hz).dh (m X hx).dh

/-- The parabolic transform with the prime weight on the compact factor,
in the convention `f' (g • Z) = f Z`. -/
def IsFaceTransform (A : ArthurHeights (Iso.refl G) (Iso.refl M) R a) (Q : Finset E)
    (C : LeviCoordinates (Iso.refl G) (Iso.refl L))
    (T : rationalPoints G → SchwartzBruhat (Space G) →ₗ[ℂ] SchwartzBruhat (Space L)) : Prop :=
  IsParabolicTransform T ∧ UniformTestPeriods T ∧
    ∃ dN : Measure (radical C), dN.IsAddHaarMeasure ∧ Matches C dN ∧
      ∀ g (f : SchwartzBruhat (Space G)) (y : Space L),
        let Φ := fun p : C.chart.K × radical C =>
          f.val (p.1.val⁻¹ • (incl C y + p.2.val)) * facePrime A Q C g p.1
        Integrable Φ (C.chart.dk.prod dN) ∧ T g f y = ∫ p, Φ p ∂C.chart.dk.prod dN
end

/-- Conjugation with one absolutely convergent integral on each proper
Levi and the full group term separated out. -/
def RegularConjugationStatement : Prop :=
  OrbitalFacesStatement.{u,w} → FaceCoordinatesStatement.{u,w} → WeightedOrbitalStatement.{u,w} →
  ParabolicDescentStatement.{u} → ParabolicDisplacementStatement.{u} →
  LieTrace.ParabolicTestStatement.{u,u} →
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    [IsAffineHom M.X.hom] [LocallyOfFiniteType M.X.hom]
    {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : Finset E} {a : Submodule ℝ E}
    (A : ArthurHeights (Iso.refl G) (Iso.refl M) R a)
    (L : ProperFace R a → GroupScheme (Spec (CommRingCat.of F)))
    [∀ q, IsAffineHom (L q).X.hom] [∀ q, LocallyOfFiniteType (L q).X.hom]
    (C : ∀ q, LeviCoordinates (Iso.refl G) (Iso.refl (L q)))
    (B : ∀ q, ArthurHeights (Iso.refl (L q)) (Iso.refl M) (leviRoots R q.val) a),
    (∀ q, ∃ p, RefinesFace A q.val (C q) (B q) p) →
    ∃ T : ∀ q, rationalPoints G → SchwartzBruhat (Space G) →ₗ[ℂ] SchwartzBruhat (Space (L q)),
      (∀ q, IsFaceTransform A q.val (C q) (T q)) ∧
      ∀ {dg : Ambient G} (m : Measures G dg) {dl : ∀ q, Ambient (L q)}
        (n : ∀ q, Measures (L q) (dl q)) (X : Space G) (hx : Regular G X),
        StabilizerInLevi A X →
        ∀ (z : ∀ q, Space (L q)) (hz : ∀ q, Regular (L q) (z q)),
          (∀ q, CompatibleFaceOrbit (C q) m (n q) X hx (z q) (hz q)) →
          ∀ (g : rationalPoints G) (f f' : SchwartzBruhat (Space G)), (∀ y, f' (g • y) = f y) →
            (∀ q, Integrable (term (z q) (quotientOne (B q) (z q)) (T q g f))
              (n q (z q) (hz q)).ν) ∧
            weightedJ A m X hx f' = weightedJ A m X hx f +
              ∑ q, weightedJ (B q) (n q) (z q) (hz q) (T q g f)

end Langlands.Endoscopy.LieTrace
