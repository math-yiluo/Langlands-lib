import Langlands.Stabilization.Local.Weighted.CoverLimitStatement
import Langlands.Stabilization.Local.Weighted.CoverEquiStatement
import Langlands.Stabilization.Local.Weighted.CoverGeneratorStatement

/-! # Weighted orbital integrals of geometric distributions under a central covering -/

noncomputable section
open Classical MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj
namespace Langlands.Stabilization.Local.Weighted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer TraceFormula.Local
open Endoscopy.GeometricTransfer QuotientIntegration HarmonicAnalysis GMFamily Twisted
open Endoscopy.Weighted.LogGerm (Torus)
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace twistedPointTotallyDisconnected

universe w
namespace CentralCoverChart
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G S M N : SourceSpace F}
  (C : CentralCoverChart G S) (D : CentralCoverChart M N)
  (L : SourceLevi G M) (K : SourceLevi S N) (U : Finset (rationalPoints M.G))

/-- Realizations of the two rows on one equisingular generator, with the
star compact allowed to depend on the Levi representative. -/
structure EquiValues (p : rationalPoints N.G) (H : Subgroup (rationalPoints M.G))
    (k : ℂ) (J : Distribution (rationalPoints G.G))
    (W : rationalPoints M.G → Distribution (rationalPoints S.G)) where
  I : Type w
  I' : Type w
  [finI : Finite I]
  [finI' : Finite I']
  V : Type w
  V' : Type w
  [nV : NormedAddCommGroup V]
  [sV : NormedSpace ℝ V]
  [dV : FiniteDimensional ℝ V]
  [mV : MeasurableSpace V]
  [bV : BorelSpace V]
  [nV' : NormedAddCommGroup V']
  [sV' : NormedSpace ℝ V']
  [dV' : FiniteDimensional ℝ V']
  [mV' : MeasurableSpace V']
  [bV' : BorelSpace V']
  A : ParabolicHeights G.α M.α I V
  B : rationalPoints M.G → ParabolicHeights S.α N.α I' V'
  volA : Measure V
  volB : Measure V'
  [haar : volA.IsAddHaarMeasure]
  [haar' : volB.IsAddHaarMeasure]
  base : A.parabolic A.base = L.L
  matchB : ∀ u ∈ U, ((B u).parabolic (B u).base).chart.j = K.L.chart.j ∧
    ∃ r e, C.IwasawaMatch A (B u) volA volB u r e
  T : PointCentralizer M.α (D.proj p)
  subgroup : H = neutralPoints T.i
  Y : A.Jordan (D.proj p)
  Z : ∀ u, (B u).Jordan p
  R : PointCentralizer G.α (A.point (D.proj p))
  hs : A.EquisingularAt R
  Q : ∀ u, PointCentralizer S.α ((B u).point p)
  ht : ∀ u, (B u).EquisingularAt (Q u)
  m : OrbitMeasure G.D.dg (neutralPoints R.i)
  n : ∀ u, OrbitMeasure S.D.dg (neutralPoints (Q u).i)
  image : neutralPoints R.i = (neutralPoints T.i).map L.L.chart.i.toMonoidHom
  sheets : C.CommonSheets L U (neutralPoints R.i) m.ν (fun u => neutralPoints (Q u).i)
    (fun u => (n u).ν)
  discr : ∀ u ∈ U, sqrtDiscriminant S.α ((B u).point (Z u).s) = sqrtDiscriminant G.α (A.point Y.s)
  target : ∀ f, J f = k * A.equisingularJ volA Y R hs m G.D.ω f
  star : ∀ u ∈ U, ∀ f, W u f = k * (B u).equisingularJ volB (Z u) (Q u) (ht u) (n u) S.D.ω f

/-- Realizations on a generator given by the convergent modified limit.
The filter compares perturbations of the two points off the root walls. -/
structure LimitValues (p : rationalPoints N.G) (H : Subgroup (rationalPoints M.G))
    (k : ℂ) (J : Distribution (rationalPoints G.G))
    (W : rationalPoints M.G → Distribution (rationalPoints S.G)) where
  A : PointPerturbation.{w} L (D.proj p)
  K' : rationalPoints M.G → SourceLevi S N
  B : ∀ u, PointPerturbation.{w} (K' u) p
  j : ∀ u, leviSpaces A.R A.a ≃ leviSpaces (B u).R (B u).a
  weights : A.D.HasAdjointWeights
  subgroup : H = neutralPoints A.C.i
  sheets : C.CommonSheets L U (A.D.stabilizer A.C) A.measure.ν
    (fun u => (B u).D.stabilizer (B u).C) (fun u => (B u).measure.ν)
  heights : ∀ u ∈ U, (K' u).L.chart.j = K.L.chart.j ∧ C.LeviHeights A (B u) u (j u)
  Q : ArthurCorrection A.jordan A.R A.a
  Z : ∀ u, ArthurCorrection (B u).jordan (B u).R (B u).a
  X : Type
  r : Filter X
  [proper : r.NeBot]
  t : X → Torus F A.T
  s : ∀ u, X → Torus F (B u).T
  approach : Tendsto t r (𝓝[A.directions] 1)
  approachStar : ∀ u ∈ U, Tendsto (s u) r (𝓝[(B u).directions] 1)
  moving : ∀ᶠ x in r, ∀ u ∈ U, D.MovingPoint A (B u) (t x) (s u x) ∧
    ∀ l, movingRoots A Q (t x) l = movingRoots (B u) (Z u) (s u x) (j u l)
  conv : A.Converges Q
  convStar : ∀ u ∈ U, (B u).Converges (Z u)
  target : ∀ f, J f = k * A.modifiedValue Q f
  star : ∀ u ∈ U, ∀ f, W u f = k * (B u).modifiedValue (Z u) f

/-- Measured generators admitting compatible realizations of the two rows. -/
def weightedGenerators (J : sourceGeom M →ₗ[ℂ] Distribution (rationalPoints G.G))
    (W : rationalPoints M.G → sourceGeom N →ₗ[ℂ] Distribution (rationalPoints S.G)) :
    Set (geomIn N D.upstairs) :=
  {δ | ∃ p ∈ D.upstairs, ∃ (A : MeasuredOrbit N p) (B : MeasuredOrbit M (D.proj p))
      (ε : geomIn M D.downstairs) (k : ℂ),
    D.Z ≤ B.H ∧ (∀ u ∈ U, D.OrbitTransport A B u) ∧
    (∀ f : coverTests D.upstairs, δ.val (N.tests.classOf f.val) = k * A.value f.val) ∧
    (∀ f : coverTests D.downstairs, ε.val (M.tests.classOf f.val) = k * B.value f.val) ∧
    (Nonempty (C.EquiValues.{w} D L K U p B.H k (J (ambient M D.downstairs ε))
        (fun u => W u (ambient N D.upstairs δ))) ∨
      Nonempty (C.LimitValues.{w} D L K U p B.H k (J (ambient M D.downstairs ε))
        (fun u => W u (ambient N D.upstairs δ))))}

end CentralCoverChart
open CentralCoverChart

/-- MW III.3.3 for distributions in the span of the realized generators. -/
def CoverWeightedLaws : Prop :=
  ArthurTermsStatement.{w} →
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {G S M N : SourceSpace F}
    (C : CentralCoverChart G S) (D : CentralCoverChart M N)
    (L : SourceLevi G M) (K : SourceLevi S N), C.LeviPassage D L K → C.fullImage.Normal →
    (∀ y ∈ C.upstairs, ∀ x, x⁻¹ * y * x ∈ C.upstairs) → HasCuts M D.downstairs →
    ∀ (U : Finset (rationalPoints M.G)), D.Representatives U →
    ∀ (T : D.Passage) (J : sourceGeom M →ₗ[ℂ] Distribution (rationalPoints G.G))
      (W : rationalPoints M.G → sourceGeom N →ₗ[ℂ] Distribution (rationalPoints S.G))
      (δ : geomIn N D.upstairs), δ ∈ Submodule.span ℂ (C.weightedGenerators.{w} D L K U J W) →
    ∀ (f : SchwartzBruhat (rationalPoints G.G))
      (φ : rationalPoints M.G → SchwartzBruhat (rationalPoints S.G)),
    (∀ u ∈ U, ∀ y ∈ C.upstairs, φ u y = f ((L.L.chart.i u)⁻¹ * C.proj y * L.L.chart.i u)) →
    J (ambient M D.downstairs (D.includeImage (T.forward δ))) f =
      (U.card : ℂ)⁻¹ * ∑ u ∈ U, (G.D.ω (L.L.chart.i u) : ℂ) * W u (ambient N D.upstairs δ) (φ u)

#check Langlands.Stabilization.Local.Weighted.CentralCoverChart.EquiValues
#check Langlands.Stabilization.Local.Weighted.CentralCoverChart.LimitValues
#check Langlands.Stabilization.Local.Weighted.CentralCoverChart.weightedGenerators
#check Langlands.Stabilization.Local.Weighted.CoverWeightedLaws
end Langlands.Stabilization.Local.Weighted
