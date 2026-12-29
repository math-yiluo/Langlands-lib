import Langlands.Stabilization.Local.TwistedReduction
import Langlands.Stabilization.Local.CompactWeightedProof
import Langlands.Endoscopy.SimultaneousTransfer.ParabolicTest
import Langlands.Endoscopy.SimultaneousTransfer.ParabolicOrbit
import Langlands.TraceFormula.Local.SemisimpleJ

/-! # Compact reduction by Iwasawa integration -/

noncomputable section
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer CompactSystem
open TraceFormula.Local MeasureTheory HarmonicAnalysis QuotientIntegration
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

section
variable {G M : Type} [Group G] [Group M] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  {B : TwistedSpace G G} {C : TwistedSpace M M}
  (P : ParabolicChart B C) {dg : Measure G} [dg.IsHaarMeasure] {dm : Measure M}

omit [LocallyCompactSpace G] in
private theorem meets_open (hi : P.Iwasawa dg dm) {U : Set G} (hu : IsOpen U)
    (hn : U.Nonempty) : ∃ (m : M) (u : P.U) (k : P.K), P.i m * (u.val * k.val) ∈ U := by
  let b : M × (P.U × P.K) → G := fun q => P.i q.1 * P.uk q.2
  have hp := hu.measure_pos dg hn
  change dg = (dm.prod (P.du.prod P.dk)).map b at hi
  rw [hi] at hp
  have hb : Measurable b := (P.i.continuous.measurable.comp measurable_fst).mul
    ((measurable_subtype_coe.comp (measurable_fst.comp measurable_snd)).mul
      (measurable_subtype_coe.comp (measurable_snd.comp measurable_snd)))
  rw [Measure.map_apply hb hu.measurableSet] at hp
  obtain ⟨⟨m, u, k⟩, h⟩ := nonempty_of_measure_ne_zero hp.ne'
  exact ⟨m, u, k, h⟩

theorem compactReduction_of_iwasawa (hi : P.Iwasawa dg dm) : CompactReduction P := by
  intro K hk
  obtain ⟨S, hs, hks⟩ := exists_compact_superset hk
  refine ⟨Prod.fst '' P.conjPreimage S, (P.isCompact_conjPreimage hs).image continuous_fst, ?_⟩
  intro y x hx
  have hc : Continuous (fun g => B.conj g (P.j y)) :=
    (ParabolicChart.continuous_conj B P.ambient).comp (continuous_id.prodMk continuous_const)
  obtain ⟨m, u, k, h⟩ := meets_open P hi (isOpen_interior.preimage hc) ⟨x, hks hx⟩
  change B.conj (P.i m * (u.val * k.val)) (P.j y) ∈ interior S at h
  rw [P.conj_iuk] at h
  exact ⟨MulOpposite.op m⁻¹, C.conj m y, ⟨_, P.mem_conjPreimage k (interior_subset h), rfl⟩,
    (ParabolicChart.conj_inv_conj C m y).symm⟩

end

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F} {L : SourceLevi X M}

private theorem raw_support (H : Geometry L) (h : H.Equi) :
    SupportedOnCompact (Conjugators (rationalTwist M.α))
      (fun p : L.L.regular => {p.val.val}) (fun p f => H.raw h p f) := by
  intro f
  let u : SchwartzBruhat (rationalPoints X.G) := f
  obtain ⟨Ω, hΩ, hv⟩ := compactReduction_of_iwasawa L.L.chart L.measures.iwasawa
    (tsupport (u : rationalPoints X.G → ℂ)) u.hasCompactSupport
  refine ⟨Ω, hΩ, fun p hp => ?_⟩
  have hn (x : rationalPoints X.G) :
      u ((rationalTwist X.α).conj x (H.D.point p.val.val)) = 0 := by
    rw [ParabolicHeights.point, H.base]
    by_contra hx
    exact Set.disjoint_singleton_left.mp hp (hv _ x (subset_tsupport _ hx))
  unfold Geometry.raw ParabolicHeights.semisimpleJ
  refine mul_eq_zero_of_right _ ?_
  apply integral_eq_zero_of_ae
  filter_upwards with q
  unfold ParabolicHeights.density weightedOrbit
  split
  · induction q using Quotient.inductionOn with
    | _ x =>
      rw [descend_mk]
      exact mul_eq_zero_of_left (mul_eq_zero_of_right _ (hn x)) _
  · exact zero_mul _

theorem twistedReduction : TwistedReductionStatement := by
  intro F _ _ _ _ _
  refine ⟨fun A => compactReduction_of_iwasawa _ A.measures.iwasawa, ?_⟩
  intro X M L
  refine ⟨compactReduction_of_iwasawa _ L.measures.iwasawa, raw_support, ?_⟩
  intro N _ _ G E reg H h S cI recu
  let q : ∀ g, L.L.regular → (E g).L.regular := fun g p => ⟨p.val, reg g p.property⟩
  have hj (p : L.L.regular) (g : N) :
      ∃ J : (G g).tests.Test →ₗ[ℂ] ℂ, ∀ f, J f = (H g).raw (h g) (q g p) f :=
    (H g).D.exists_linearMap_semisimpleJ (H g).dV
      ((G g).D.model ((H g).ambient (q g p))).toSemisimpleModel (h g (q g p))
      ((G g).D.neutral _) (G g).D.ω (G g).D.continuous
  choose J he using hj
  refine CompactSystem.support S _ (fun p : L.L.regular => {p.val.val}) J cI ?_ ?_
  · intro p g f
    rw [he]
    exact recu p g f
  · intro g f
    obtain ⟨Ω, hΩ, hv⟩ := raw_support (H g) (h g) f
    exact ⟨Ω, hΩ, fun p hp => (he p g f).trans (hv (q g p) hp)⟩

end Langlands.Stabilization.Local.Twisted
