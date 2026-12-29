import Langlands.Stabilization.Local.TwistedConstruction
import Langlands.Stabilization.Local.CompactWeightedProof
import Langlands.Stabilization.Local.EndoscopicQuotientProof
import Langlands.Stabilization.Local.EndoscopicLinkProof
import Langlands.Stabilization.Local.WeightedDifferenceProof
import Langlands.Stabilization.Local.CompactClassProof
import Langlands.Stabilization.Local.Weighted.SourceStabilityProof
import Langlands.Stabilization.Local.Weighted.GermsProof
import Langlands.Stabilization.Local.EpsilonGermProof
import Langlands.Stabilization.Local.EpsilonMapProof
import Langlands.Stabilization.Local.Schwartz.CoefficientProof
import Langlands.Endoscopy.SimultaneousTransfer.NormDensity
import Langlands.GroupScheme.Reductive.RationalPointDensityProof

/-! # A fixed geometric lift works on every admitted character family -/

noncomputable section
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Langlands.Stabilization.Local.Weighted EndoscopicSpectrum Schwartz
open HarmonicAnalysis HarishChandraSchwartz
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

universe v

private theorem spectrum_lift {V : Type v} [AddCommGroup V] [Module ℝ V] {Λ : AddSubgroup V}
    {κ : Type v} (coroot : κ → V) {M : Type*} [Group M] [TopologicalSpace M]
    [IsTopologicalGroup M] [T2Space M] [LocallyCompactSpace M] [TotallyDisconnectedSpace M]
    {D : HeightChart M Λ} {j : Type*} (O : OrbitalChart D j) (π : Set (O.compact.Q →ₗ[ℂ] ℂ))
    (S : Set j) (value : j → ℂ) (φ : D.ac)
    (hK : ∃ K : CompactOpenSubgroup M, IsBiInvariant K.toSubgroup φ.val)
    (hr : ∀ i ∈ S, O.almost.orbital i φ = value i)
    (h : HasSpectrum O coroot π (O.almost.classOf φ)) :
    EpsilonSchwartz.IsSchwartzRepresentative coroot O π S value φ := by
  refine ⟨hK, hr, ?_, ?_⟩
  · rintro _ ⟨T, hT, rfl⟩
    rw [← (orbitalClassCoefficient O).1 T φ]
    exact h.1 T hT
  · intro T hT
    obtain ⟨F, hF, he⟩ := h.2 T hT
    refine ⟨F, hF, ?_⟩
    unfold spectralFunction
    rw [← (orbitalClassCoefficient O).1 T φ]
    exact he

private theorem exterior_laws (h : TwistedLinksStatement) : ExteriorLaws :=
  ⟨h, sourceStabilityLaws, CompactSystem.link, LinkExpansion.endoscopicLink,
    LinkPair.weightedDifference, OrbitalChart.compactClass, CompactSystem.support, supportTransfer⟩

set_option maxHeartbeats 600000 in
theorem twistedConstruction : TwistedConstructionStatement := by
  intro links exterior dim hmap suppM suppX patch evaluate spectral lattice projected heights realized
    F _ _ _ _ _ X M t L C N _ _ _ _ D S H Y _ _ _ Z _ _ _ A B sep G
  let inputs : LocalData C A B :=
    { E := G.E
      regular := G.regular
      dense := LeviPerturbation.dense_common L.L
      nonzero := G.nonzero
      finite := fun y => (dim A y).1
      germs := G.germs }
  have away := (exterior (exterior_laws links) S H A B).2
  obtain ⟨domain, rep, pairing⟩ := hmap suppM suppX (Epsilon.exceptional ordinaryShalikaLaws)
    Epsilon.epsilonGerm patch evaluate Epsilon.epsilonMap orbitalQuotient
    ordinaryShalikaLaws ordinaryShalikaLaws C A B sep inputs _ away
  obtain ⟨u, hu⟩ := rep.2.2.2.2
  refine ⟨domain, rep, pairing, u, hu, ?_⟩
  intro A₀ i E _ _ _ R Rr V
  obtain ⟨e, he, hT, hs⟩ := spectral lattice projected reductiveRationalPointDensity
    orbitalQuotient heights realized M V
  refine ⟨e, he, hT, ?_⟩
  intro T O κ coroot π f hO hE
  have span := (hs T C A B S.ordinaryTheta S.endoscopicTheta rep coroot π f hO hE).2.1
  refine ⟨span, spectrum_lift coroot O _ _ _ _ ?_ ?_ ?_⟩
  · obtain ⟨K, hK⟩ := (hu f).2
    refine ⟨K, ?_⟩
    rw [T.val]
    exact hK
  · intro p hp
    change ((chart M).reindex e).orb.almost.eval p
      (((chart M).reindex e).orb.almost.classOf (T.test (u f))) = _
    rw [← T.classOf, T.eval, (hu f).1]
    exact rep.1 f p hp
  · have hclass : O.almost.classOf (T.test (u f)) = T.classes (epsilon C B f) :=
      (T.classOf (u f)).symm.trans (congrArg T.classes (hu f).1)
    exact (congrArg (HasSpectrum O coroot (Submodule.span ℂ π)) hclass).mpr span

end Langlands.Stabilization.Local.Twisted
