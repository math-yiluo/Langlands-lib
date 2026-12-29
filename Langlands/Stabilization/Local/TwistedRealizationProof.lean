import Langlands.Stabilization.Local.TwistedRealization
import Langlands.Stabilization.Local.TwistedBoundsProof
import Langlands.Stabilization.Local.TwistedArthurProof
import Langlands.Stabilization.Local.TwistedLiftProof
import Langlands.Stabilization.Local.TwistedLinksProof
import Langlands.Stabilization.Local.TwistedPatchingProof
import Langlands.Stabilization.Local.TwistedDimensionProof
import Langlands.Stabilization.Local.TwistedSupportProof
import Langlands.Stabilization.Local.TwistedDetectionProof
import Langlands.Stabilization.Local.TwistedEquisingularProof
import Langlands.Stabilization.Local.TwistedGermProof
import Langlands.Stabilization.Local.EpsilonPatchProof
import Langlands.Stabilization.Local.EpsilonEvaluationProof
import Langlands.Stabilization.Local.Weighted.LocalRowsProof
import Langlands.Stabilization.Local.Weighted.WeightedQuotientProof
import Langlands.Stabilization.Local.TwistedLatticeProof
import Langlands.Stabilization.Local.ProjectedLatticeProof
import Langlands.GroupScheme.Reductive.RationalPointDensityProof
import Langlands.Stabilization.Local.HeightChangeProof
import Langlands.Stabilization.Local.EpsilonSpectrumProof
import Langlands.Stabilization.Local.EndoscopicSpectrumProof
import Langlands.Stabilization.Local.Schwartz.CoefficientProof
import Langlands.Stabilization.Local.Schwartz.FourierSeriesProof

/-! # The geometric formula and uniform spectral bounds for one lift -/

noncomputable section
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Langlands.Stabilization.Local.Weighted EndoscopicSpectrum Schwartz
open HarmonicAnalysis HarishChandraSchwartz
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

universe v
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
  {t : LocalTriplet X} {L : SourceLevi X M} {C : ComparisonInputs t L}

private theorem on_orbits (D : ArthurData.{v} L) (h : RegularIntegral C D)
    (B : StableCoordinates X) (u : tests t B.param.P.value →ₗ[ℂ] (twistedHeight M.α).ac)
    (hu : ∀ f, (sourceChart M).almost.classOf (u f) = epsilon C B.coord f)
    (hr : ∀ f : tests t B.param.P.value, ∀ p : L.L.regular,
      (sourceChart M).almost.eval p.val (epsilon C B.coord f) = regularRow C f.val p) :
    OrbitFormula C D B u := by
  intro p
  obtain ⟨le, reg⟩ := (sourceStabilityLaws M X).1 L
  have hp := le (reg p)
  refine ⟨hp, ?_⟩
  intro d hd f hf
  have he : C.E.integral C.stable (M.tests.eval p.val) = C.E.weighted C.stable d := by
    rw [← hd]
    exact endoscopicIntegral_transfer (fun i => (C.E.levi i).entry)
      (fun i => stableGeom (C.E.levi i).Y)
      (fun i => (C.E.ambient i).individual (C.stable i)) C.descends d
  have hi := ((localRowsLaws X).2 M L C.invariant).2 C.invariant.integral
  have hx := hi.mp (fun _ _ => rfl) ⟨M.tests.eval p.val, hp⟩ f
  dsimp only at hx
  refine (congrArg ((sourceChart M).almost.eval p.val) (hu ⟨X.tests.classOf f, hf⟩)).trans
    ((hr _ p).trans ?_)
  change C.E.integral C.stable (M.tests.eval p.val) (X.tests.classOf f) -
    C.invariant.integral (M.tests.eval p.val) (X.tests.classOf f) = _
  rw [he, hx, h p hp f, sub_sub_eq_add_sub, add_sub_right_comm]

variable {N : Type} [PartialOrder N] [OrderBot N] [OrderTop N] [Fintype N]
  {G : N → SourceSpace F} (S : LinkData C (fun g => chart (G g)))

set_option maxHeartbeats 800000 in
private theorem every_spectrum (A : StableCoordinates M) (B : StableCoordinates X)
    (rep : Epsilon.Realizes (chart M) X.tests A.coord.index B.coord.index
      (exceptional t B.param.P.value) L.L.regular C.invariant.integral (C.E.integral C.stable)
      A.coord.param (S.ordinaryTheta - S.endoscopicTheta) (epsilon C B.coord))
    (u : tests t B.param.P.value →ₗ[ℂ] (twistedHeight M.α).ac)
    (hu : ∀ f, (sourceChart M).almost.classOf (u f) = epsilon C B.coord f ∧
      ∃ K : CompactOpenSubgroup (rationalPoints M.G), IsBiInvariant K.toSubgroup (u f).val) :
    UniformSpectrum.{v,0} S B.coord u := by
  intro A₀ i E _ _ _ R Rr V
  obtain ⟨_, full, e, he⟩ :=
    twistedLattice projectedLattice reductiveRationalPointDensity M V
  refine ⟨e, he, (Epsilon.heightChange.{0,0,0,v,0,0} orbitalQuotient (chart M) e).1, ?_⟩
  intro T O κ coroot π f hO hE
  obtain ⟨c, hc⟩ := rep.2.2.2.1
  have eq : T.classes (epsilon C B.coord f) = T.classes (S.ordinaryTheta f.val) -
      T.classes (S.endoscopicTheta f.val) + O.ofCompact (c f) := by
    refine (congrArg T.classes (hc f)).trans ?_
    exact (map_add T.classes _ _).trans
      (congrArg₂ (· + ·) (map_sub T.classes _ _) (T.compact (c f)))
  have correction := (EpsilonSpectrum.epsilonSpectrum
    (EndoscopicSpectrum.linear fourierSeries) orbitalClassCoefficient).2 full coroot O π
  have span := (correction.2 _ _ _ (c f) eq hO hE).2
  have localClass : O.almost.classOf (T.test (u f)) = T.classes (epsilon C B.coord f) :=
    (T.classOf (u f)).symm.trans (congrArg T.classes (hu f).1)
  have spec := (congrArg (HasSpectrum O coroot (Submodule.span ℂ π)) localClass).mpr span
  refine ⟨span, (hu f).2.imp fun K hK => ?_, ?_, ?_, ?_⟩
  · rw [T.val]
    exact hK
  · intro p hp
    change O.almost.eval p (O.almost.classOf (T.test (u f))) = _
    rw [localClass]
    exact (T.eval p _).trans (rep.1 f p hp)
  · rintro _ ⟨χ, hχ, rfl⟩
    erw [← (orbitalClassCoefficient O).1 χ (T.test (u f))]
    exact spec.1 χ hχ
  · intro χ hχ
    obtain ⟨r, h, hr⟩ := spec.2 χ hχ
    refine ⟨r, h, ?_⟩
    unfold spectralFunction
    erw [← (orbitalClassCoefficient O).1 χ (T.test (u f))]
    exact hr

set_option maxHeartbeats 1000000 in
theorem twistedRealization : TwistedRealizationStatement.{v} := by
  intro F _ _ _ _ _ X M t L C D hd N _ _ _ _ G S T _ _ _ P H A B b hc hb I J hi hj h
  have hexp : Expansions twistedDimension C I J A B := by
    intro y
    obtain ⟨z, hz⟩ := h y
    exact ⟨z, hz (twistedDimension A.coord y).1 (twistedDimension B.coord z).1⟩
  have away := (twistedBounds (by
    intro F' _ _ _ _ _ X' M' L' D
    have a := twistedArthur.{v,0,0} D
    refine ⟨a.1, a.2.1, a.2.2.1, ?_⟩
    intro T' _ U' _ P' Q' r hr hp f
    obtain ⟨K, hk, he⟩ := a.2.2.2.2 P' Q' r hr hp f
    exact ⟨K, hk, fun p h => (he p h).1⟩) twistedLift twistedLinks S P H).2.2.2
    A.coord B.coord b hc hb
  obtain ⟨dom, rep, fibre, geom⟩ := twistedPatching twistedDimension twistedSupport
    twistedDetection twistedEquisingular twistedGerm (Epsilon.detection orbitalQuotient)
    Epsilon.evaluation C I J hi hj A B hexp _ away
  obtain ⟨u, hu⟩ := rep.2.2.2.2
  exact ⟨dom, rep, fibre, geom, (twistedLift C.E P H.labels).2, u, hu,
    on_orbits D hd B u (fun f => (hu f).1) (fun f p => rep.1 f p.val p.property),
    every_spectrum S A B rep u hu⟩

end Langlands.Stabilization.Local.Twisted
