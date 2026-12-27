import Langlands.Stabilization.Local.TwistedMeasuredDefect
import Langlands.Stabilization.Local.Weighted.EndoscopicInductionStatement
import Langlands.Stabilization.Local.Weighted.DescentGeometryStatement
import Langlands.Stabilization.Local.Weighted.LeviHeightStatement

/-! # Proper induction and the compact components of the measured defect -/

noncomputable section
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer HarmonicAnalysis
open Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

universe v w z
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M R : SourceSpace F}
  {t : LocalTriplet X} {L : SourceLevi X M}

/-- The normalized parabolic integral represents a map on compact orbital classes. -/
def NormalizedTerm (U : SourceLevi M R) (c : M.tests.Q →ₗ[ℂ] R.tests.Q) : Prop :=
  ∀ f : SchwartzBruhat (rationalPoints M.G), ∃ g : SchwartzBruhat (rationalPoints R.G),
    R.tests.classOf g = c (M.tests.classOf f) ∧
    ∀ m, g m = U.L.chart.constant M.D.ω f m

/-- The ordinary descent formula and individual endoscopic descent in a common
family of Levi coordinates. Each lower endoscopic term is evaluated on the
transfer of the individual stable distribution, as in MW II.1.15. -/
structure InducedRows (C : ComparisonInputs t L) (I : ComparisonDomain)
    (U : SourceLevi M R) (K : SourceLevi X R) (E : LeviTransfers K)
    (V : Type z) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (Λ : Type) [Fintype Λ] where
  chain : ∀ m, K.L.chart.j m = L.L.chart.j (U.L.chart.j m)
  aG : Submodule ℝ V
  aM : Submodule ℝ V
  aR : Submodule ℝ V
  aL : Λ → Submodule ℝ V
  gm : aG ≤ aM
  strict : aM < aR
  gl : ∀ l, aG ≤ aL l
  lr : ∀ l, aL l ≤ aR
  Y : Λ → SourceSpace F
  upper : ∀ l, SourceLevi X (Y l)
  lower : ∀ l, SourceLevi (Y l) R
  factor : ∀ l m, K.L.chart.j m = (upper l).L.chart.j ((lower l).L.chart.j m)
  s : ∀ l, LocalTriplet (Y l)
  row : ∀ l, ComparisonInputs (s l) (lower l)
  prior : ∀ l, aL l ≠ aG → TripletPrior (s l).kind (s l).dimSC t.kind t.dimSC
  domain : ∀ l, aL l ≠ aG → I (row l)
  c : M.tests.Q →ₗ[ℂ] R.tests.Q
  normalized : NormalizedTerm U c
  f : ∀ l, X.tests.Q →ₗ[ℂ] (Y l).tests.Q
  constant : ∀ l, NormalizedTerm (upper l) (f l)
  ordinary : ∀ τ ∈ sourceGeom R, C.invariant.integral (c.dualMap τ) =
    ∑ l, (descentD aG aR aM (aL l) : ℂ) • (f l).dualMap ((row l).invariant.integral τ)
  j : E.Idx → C.E.Idx
  c' : ∀ i, (C.E.levi (j i)).Y.tests.Q →ₗ[ℂ] (E.levi i).Y.tests.Q
  allowed : ∀ i, ∀ δ ∈ stableGeom (E.levi i).Y,
    (c' i).dualMap δ ∈ stableGeom (C.E.levi (j i)).Y
  transfer : ∀ i b, (E.levi i).entry.transfer (c b) = c' i ((C.E.levi (j i)).entry.transfer b)
  individual : ∀ i, ∀ δ ∈ stableGeom (E.levi i).Y,
    (C.E.ambient (j i)).individual (C.stable (j i)) ((c' i).dualMap δ) =
      ∑ l, (descentD aG aR aM (aL l) : ℂ) • (f l).dualMap
        ((row l).E.integral (row l).stable ((E.levi i).entry.transfer.dualMap δ))

def TwistedCuspidalStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {t : LocalTriplet X} {L : SourceLevi X M} {C : ComparisonInputs t L}
    {N : Type} [PartialOrder N] [OrderBot N] [OrderTop N] [Fintype N]
    {G : N → SourceSpace F} {U : ∀ g, SourceLevi (G g) M}
    {D : PointFamily.{v} U} {S : CompactSystem (fun g => (G g).tests)}
    {H : PointLaws D S} {P : PointMeasures D} {O : OrdinaryMaps H}
    {A : StableCoordinates M} (_ : MeasuredPair.{v,w} C A P O)
    (B : StableCoordinates X) (I : ComparisonDomain) (J : GermPairDomain),
    LocalInductionHypotheses (ComparisonAssertion I) t L →
    LocalInductionHypotheses (GermPairAssertion J) t L →
    (∀ dim : TwistedDimensionStatement.{0}, Expansions dim C I J A B) →
    ∀ {R : SourceSpace F} {W : SourceLevi M R} {K : SourceLevi X R} {E : LeviTransfers K}
      {V : Type z} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
      {Λ : Type} [Fintype Λ] (T : InducedRows C I W K E V Λ),
    (∀ τ ∈ sourceGeom R, T.c.dualMap τ ∈ sourceGeom M ∧
      C.E.integral C.stable (T.c.dualMap τ) = C.invariant.integral (T.c.dualMap τ) ∧
      ∀ f : tests t B.param.P.value,
        (∑ᶠ a, (T.c.dualMap τ).comp ((sourceChart M).component a)) (epsilon C B.coord f) = 0) ∧
    ∀ f a, T.c ((sourceChart M).component a (epsilon C B.coord f)) = 0

end Langlands.Stabilization.Local.Twisted
