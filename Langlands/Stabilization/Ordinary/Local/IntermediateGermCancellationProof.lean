import Langlands.Stabilization.Ordinary.Local.IntermediateGermCancellation
import Langlands.Stabilization.Ordinary.Local.RegularEquisingularProof

/-! # Comparing the two developments before cancellation at the ambient group -/

open Filter Topology Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.GeometricTransfer Langlands.Stabilization.Local.Weighted
open Langlands.Endoscopy.Weighted.OrbitalGerm Langlands.GroupScheme
open scoped Langlands.Endoscopy.SimultaneousTransfer.PointInstances

set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary.Local

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F} {L : SourceLevi X M}
  {t : LocalTriplet X} {P : ComparisonDomain} {Q : GermPairDomain} {D : GermCentre M}

open scoped CategoryTheory.MonObj in
omit [CharZero F] in
private theorem measured_apply {B : Submodule ℂ (Dist M.tests)}
    {I J : Dist M.tests →ₗ[ℂ] Dist X.tests} (h : MeasuredAgreement M X B I J)
    {δ : Dist M.tests} (hδ : δ ∈ B) : I δ = J δ := by
  apply LinearMap.ext
  intro f
  obtain ⟨v, hv⟩ := (HaarLine.distCoord M.D.dg B).surjective ⟨δ, hδ⟩
  obtain ⟨w, hw⟩ := (HaarLine.testCoord X.D.dg X.tests.Q).surjective f
  have e := h v w
  change I ((HaarLine.distCoord M.D.dg B v).val) (HaarLine.testCoord X.D.dg X.tests.Q w) =
    J ((HaarLine.distCoord M.D.dg B v).val) (HaarLine.testCoord X.D.dg X.tests.Q w) at e
  rw [hv, hw] at e
  exact e

private theorem cancel_term (hp : LocalInductionHypotheses (ComparisonAssertion P) t L)
    (hq : LocalInductionHypotheses (GermPairAssertion Q) t L) (m : GermPairTerm P Q t L D) :
    ∀ᶠ γ in D.near (equisingularSupport L),
      m.rows.E.integral m.rows.stable (m.gE γ) = m.rows.invariant.integral (m.g γ) := by
  have ha : EndoscopicWeightedIdentity m.rows := hp.2 m.levi.upper m.larger m.rows m.selected
  have hb : EndoscopicGermIdentity m.levi.lower D m.target m.gE m.g :=
    hq.1 m.triplet m.prior m.levi.lower m.lower D m.target m.gE m.g m.contains m.germs
  have hn : D.near (equisingularSupport L) ≤ D.near (equisingularSupport m.levi.lower) :=
    inf_le_inf le_rfl (principal_mono.mpr m.restrict)
  filter_upwards [hb.filter_mono hn] with γ hγ
  rw [hγ.1]
  exact measured_apply ha hγ.2.1

theorem intermediateGermCancellation : IntermediateGermCancellationStatement := by
  intro F _ _ _ _ _ X M t L D P Q hp hq H _ m N R
  have he : endoscopicMiddle m =ᶠ[N] invariantMiddle m := by
    have hm := eventually_all.mpr fun i => cancel_term hp hq (m i)
    filter_upwards [hm] with γ hγ
    simp only [endoscopicMiddle, invariantMiddle, LinearMap.sum_apply, LinearMap.comp_apply]
    exact Finset.sum_congr rfl fun i _ => hγ i
  refine ⟨he, ?_⟩
  intro C U gE g h f E eqn
  have hu : ∀ᶠ γ in N, eqn γ := by
    filter_upwards [he, h.1.2 f, h.2.2 f] with γ hγ hE hI
    simp only [LinearMap.add_apply, LinearMap.comp_apply] at hE hI
    dsimp only [eqn, E, weightedDefect]
    simp only [LinearMap.sub_apply, hE, hI, hγ]
    abel
  exact ⟨hu, ((regularEquisingular F X M L).2 D).eventually hu⟩

end Langlands.Stabilization.Ordinary.Local
