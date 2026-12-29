import Langlands.Stabilization.Local.TwistedGerm
import Langlands.Stabilization.Local.Weighted.SourceStabilityProof
import Langlands.Stabilization.Local.Weighted.GermsProof
import Langlands.Stabilization.Local.EpsilonGermProof

/-! # Subtracting weighted expansions on the equisingular support -/

noncomputable section
open Filter
namespace Langlands.Stabilization.Local.Twisted
open Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
  {t : LocalTriplet X} {L : SourceLevi X M} {P : ComparisonDomain}
  {Q : GermPairDomain} {D : GermCentre M}

private theorem cancel_term (hI : LocalInductionHypotheses (ComparisonAssertion P) t L)
    (hg : LocalInductionHypotheses (GermPairAssertion Q) t L)
    (m : GermPairTerm P Q t L D) :
    ∀ᶠ d in D.near (equisingularSupport L),
      m.rows.E.integral m.rows.stable (m.gE d) = m.rows.invariant.integral (m.g d) := by
  have larger := hI.2 m.levi.upper m.larger m.rows m.selected
  have eq := ((sourceStabilityLaws m.levi.Y X).2.2 (sourceGeom m.levi.Y)
    (m.rows.E.integral m.rows.stable)).1 m.rows.invariant.integral |>.mp larger
  have lower := hg.1 m.triplet m.prior m.levi.lower m.lower D m.target m.gE m.g
    m.contains m.germs
  have sub : D.near (equisingularSupport L) ≤ D.near (equisingularSupport m.levi.lower) :=
    inf_le_inf le_rfl (principal_mono.mpr m.restrict)
  filter_upwards [lower.filter_mono sub] with d hd
  rw [hd.1]
  exact eq _ hd.2.1

omit [CharZero F] in
private theorem centre_support (D : GermCentre M) :
    D.distributions = supportedOn M.tests D.index {D.c} := by
  have hf : ∀ x, TwistedSemisimple M.α x →
      (x ∈ D.param.fibre D.c ↔ D.param.P.value x ∈ ({D.c} : Set D.param.T)) :=
    fun _ h => ⟨fun hx => hx.2, fun hx => ⟨h, hx⟩⟩
  unfold GermCentre.distributions
  rw [sourceOver_eq M D.param.P D.param.jordan D.orbits hf,
    (sourceTests M.d D.param.P).supported_eq_sum (Set.finite_singleton D.c)]
  unfold supportedOn geometric
  rw [iSup_subtype]

theorem twistedGerm : TwistedGermStatement := by
  intro F _ _ _ _ _ X M t L C P Q hI hg D U S Δ N
  have mid : ∀ᶠ d in N,
      (∑ i, (S.term i).rows.E.integral (S.term i).rows.stable ((S.term i).gE d)) =
        ∑ i, (S.term i).rows.invariant.integral ((S.term i).g d) := by
    filter_upwards [eventually_all.mpr (fun i => cancel_term hI hg (S.term i))] with d hd
    exact Finset.sum_congr rfl (fun i _ => hd i)
  have formula (f : X.tests.Q) :
      ∀ᶠ d in N, Δ d f = Δ (D.ordinary d) f + (S.gE - S.g) d f := by
    filter_upwards [mid, S.ordinary.2 f, S.endoscopic.2 f] with d hm ho he
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sum_apply] at ho he
    have hm' := LinearMap.congr_fun hm f
    simp only [LinearMap.sum_apply] at hm'
    rw [hm'] at he
    simp only [Δ, LinearMap.sub_apply, ho, he]
    abel
  have laws := ordinaryShalikaLaws M.tests D.param.T D.index {D.c} (Set.finite_singleton D.c)
  let _ : FiniteDimensional ℂ (LocalTests M.tests (regularNear M.tests D.index {D.c})) :=
    D.finite
  obtain ⟨φ, hφ⟩ := Epsilon.interpolation M.tests X.tests (regularNear M.tests D.index {D.c}) Δ
  refine ⟨mid, formula, φ, ?_, ?_⟩
  · rw [centre_support D, ← laws.1]
    exact hφ
  intro f hf
  have top : ∀ᶠ d in N, S.gE d f = S.g d f := by
    by_cases hx : U.c ∈ exceptional t U.param.P.value
    · have hz := ((Epsilon.exceptional ordinaryShalikaLaws X.tests U.index).2
        (exceptional t U.param.P.value) f).mp hf U.c hx
      exact Eventually.of_forall fun d => (hz _ (S.endoscopic.1 ⟨d, rfl⟩)).trans
        (hz _ (S.ordinary.1 ⟨d, rfl⟩)).symm
    · exact (S.comparison hx).mono fun d hd => LinearMap.congr_fun hd.1 f
  have near : N ≤ nearClasses M.tests D.index {D.c} := inf_le_left
  filter_upwards [formula f, top, (laws.2.2.1.2 (φ f)).filter_mono near] with d he ht hs
  have h : Δ d f = Δ (D.ordinary d) f := by
    rw [he]
    simp only [LinearMap.sub_apply, ht, sub_self, add_zero]
  exact ⟨h, h.trans ((hφ f (D.ordinary d) (laws.2.2.1.1 ⟨d, rfl⟩)).symm.trans hs)⟩

end Langlands.Stabilization.Local.Twisted
