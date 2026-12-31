import Langlands.Endoscopy.LieTrace.PairSplitting
import Langlands.Endoscopy.LieTrace.FaceCoordinates
import Langlands.Endoscopy.LieTrace.ParabolicDisplacement

/-! # Splitting the two-test integral into Levi orbital integrals -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis LieKernel MeasureTheory QuotientIntegration SimultaneousTransfer
open Langlands.TraceFormula.Local GMFamily Classical LieParabolic
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances
universe u w

section
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
  {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Finset E} {a : Submodule ℝ E}
  {A : ArthurHeights (Iso.refl G) (Iso.refl M) R a} {dg : Ambient G}

/-- A Levi chart for a face with compatible heights and Haar measures. -/
structure FaceLevi (A : ArthurHeights (Iso.refl G) (Iso.refl M) R a)
    (Q : Finset E) (dg : Ambient G) where
  L : GroupScheme (Spec (CommRingCat.of F))
  [affine : IsAffine L.X.left]
  [finiteType : LocallyOfFiniteType L.X.hom]
  reductive : IsConnectedReductive L
  C : LeviCoordinates (Iso.refl G) (Iso.refl L)
  B : ArthurHeights (Iso.refl L) (Iso.refl M) (leviRoots R Q) a
  p : (rationalCharacters L →+ ℝ) →ₗ[ℝ] a
  refines : RefinesFace A Q C B p
  dl : Ambient L
  measures : Measures L dl
  iwasawa : C.chart.Iwasawa dg.val dl.val

attribute [instance] FaceLevi.affine FaceLevi.finiteType

namespace FaceLevi
variable {Q : Finset E}

/-- A preimage of the regular element with compatible stabilizer measures. -/
structure Lift (U : FaceLevi A Q dg) (m : Measures G dg) (X : Space G) where
  z : Space U.L
  regular : Regular U.L z
  image : incl U.C z = X
  ambient : Regular G (incl U.C z)
  e : torus U.L z ≃ₜ* torus G (incl U.C z)
  induced : ∀ t, (e t).val = U.C.chart.i t.val
  preserves : MeasurePreserving e (U.measures z regular).dh (m (incl U.C z) ambient).dh

/-- Absolute convergence and the constant-coefficient parabolic integral. -/
def IsTransform (U : FaceLevi A Q dg) (dN : Measure (radical U.C))
    (T : SchwartzBruhat (Space G) →ₗ[ℂ] SchwartzBruhat (Space U.L)) : Prop :=
  dN.IsAddHaarMeasure ∧ Matches U.C dN ∧
    ∀ (f : SchwartzBruhat (Space G)) (y : Space U.L),
      let Φ := fun p : U.C.chart.K × radical U.C =>
        f.val (p.1.val⁻¹ • (incl U.C y + p.2.val))
      Integrable Φ (U.C.chart.dk.prod dN) ∧ T f y = ∫ p, Φ p ∂U.C.chart.dk.prod dN

/-- A Levi orbital integral on each face. Values outside the face set
occur only in summands with vanishing splitting coefficient. -/
def factor (U : ∀ Q : faces R a, FaceLevi A Q.val dg)
    (T : ∀ Q, SchwartzBruhat (Space G) →ₗ[ℂ] SchwartzBruhat (Space (U Q).L))
    {m : Measures G dg} {X : Space G} (Z : ∀ Q, (U Q).Lift m X)
    (Q : Finset E) (f : SchwartzBruhat (Space G)) : ℂ :=
  if h : Q ∈ faces R a then
    let i : faces R a := ⟨Q,h⟩
    weightedJ (U i).B (U i).measures (Z i).z (Z i).regular (T i f)
  else 0

end FaceLevi
end

/-- Splitting with a single choice of parabolic transforms for all regular
elements, splitting sections and pairs of tests. -/
def PairDescentStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
    {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : Finset E} {a : Submodule ℝ E}
    (A : ArthurHeights (Iso.refl G) (Iso.refl M) R a) {dg : Ambient G},
    IsConnectedReductive G →
    ∀ U : ∀ Q : faces R a, FaceLevi A Q.val dg,
    ∃ (dN : ∀ Q, Measure (radical (U Q).C))
      (T : ∀ Q, SchwartzBruhat (Space G) →ₗ[ℂ] SchwartzBruhat (Space (U Q).L)),
      (∀ Q, (U Q).IsTransform (dN Q) (T Q)) ∧
      ∀ (m : Measures G dg) (X : Space G) (hx : Regular G X), StabilizerInLevi A X →
      ∀ Z : ∀ Q, (U Q).Lift m X,
      (∀ (Q : faces R a) f, faceWeightedJ A m X hx Q.val f = FaceLevi.factor U T Z Q.val f) ∧
      ∀ (D : SplittingFaces R a) f f', regularWeightedPair A m X hx f f' =
        ∑ L ∈ leviSpaces R a, ∑ K ∈ leviSpaces R a, (dCoeff R a L K : ℂ) *
          FaceLevi.factor U T Z ((D.pair L K).1.image Neg.neg) f *
          FaceLevi.factor U T Z (D.pair L K).2 f'

end Langlands.Endoscopy.LieTrace
