import Langlands.Covering.KazhdanPatterson.KPRankTwoProjectedClassKernel
import Langlands.Covering.KazhdanPatterson.KPJointPeriodMeasure

noncomputable section
open MeasureTheory Set
open scoped CompactlySupported Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.Global Langlands.QuotientIntegration Langlands.TraceFormula _root_.Topology

variable {A G H : Type*} [Group A] [Group G] [Group H] (Δ : Subgroup H)
  (p : G →* H) (hs : Function.Surjective p) (σ : A →* G)

/-- The contribution of one rational conjugacy class to the period on the base quotient. -/
def projectedClassPeriod [MeasurableSpace (LeftQuotient Δ)] (ν : Measure (LeftQuotient Δ))
    (u : G → ℂ) (B : Set (LeftQuotient Δ)) (D : ConjClasses A) : ℂ :=
  ∫ q in B, projectedClassKernel Δ p hs σ u D q ∂ν

variable {Δ p σ} {Γ : Subgroup G} {ι : A →* H} (hi : Function.Injective σ)
  (hΓ : σ.range = Γ) (hΔ : ι.range = Δ) (hp : ∀ x, p (σ x) = ι x)
  (hz : p.ker ≤ Subgroup.center G) (hm : Γ.map p = Δ)

include hΔ hp hz in
theorem projectedClassKernel_projection (u : G → ℂ) (D : ConjClasses A) (q : LeftQuotient Γ) :
    projectedClassKernel Δ p hs σ u D (kpPeriodProjection p Γ Δ hm q) =
      rationalClassKernel Γ σ u D q := by
  conv_lhs => rw [← Quotient.out_eq q]
  exact projectedClassKernel_mk hs hΔ hp hz u D q.out

variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [DiscreteTopology Γ]
include hi hΓ hΔ hp hz

/-- The classes of the rational subgroup upstairs give the full projected diagonal. -/
theorem hasSum_projectedClassKernel (u : C_c(G, ℂ)) (q : LeftQuotient Δ) :
    HasSum (fun D => projectedClassKernel Δ p hs σ u D q) (kpProjectedDiagonal p Γ Δ hm hs u q) := by
  obtain ⟨x,rfl⟩ := kpPeriodProjection.surjective p Γ Δ hm hs q
  simp only [projectedClassKernel_projection hs hΔ hp hz hm, kpProjectedDiagonal.apply p Γ Δ hm hs hz]
  exact hasSum_rationalClassKernel hi hΓ u x

variable [LocallyCompactSpace G] [TopologicalSpace H] [IsTopologicalGroup H]
  (ho : IsOpenQuotientMap p)
include ho

/-- On compact neighborhoods upstairs only finitely many rational elements contribute,
even before summing over classes. -/
theorem continuous_projectedClassKernel (u : C_c(G, ℂ)) (D : ConjClasses A) :
    Continuous (projectedClassKernel Δ p hs σ u D) := by
  rw [(leftQuotient_isOpenQuotientMap Δ).isQuotientMap.continuous_iff,
    ho.isQuotientMap.continuous_iff]
  let i : {x : A // ConjClasses.mk x = D} → Γ := fun x =>
    ⟨σ x.val, hΓ ▸ (show σ x.val ∈ σ.range from ⟨_,rfl⟩)⟩
  have hii : Function.Injective i := fun _ _ h => Subtype.ext (hi (congrArg Subtype.val h))
  let v := fun (x : {x : A // ConjClasses.mk x = D}) (g : G) => u (g⁻¹ * σ x.val * g)
  have hf : LocallyFinite fun x => Function.support (v x) := by
    intro g
    obtain ⟨S,hS,hg⟩ := exists_compact_mem_nhds g
    refine ⟨S,hg,((finite_twistedKernel_support Γ (MonoidHom.id G) continuous_id u hS hS).preimage
      hii.injOn).subset ?_⟩
    rintro x ⟨z,hz',hzS⟩
    exact ⟨z,hzS,z,hzS,hz'⟩
  have hc : ∀ x, Continuous (v x) := fun _ =>
    u.continuous.comp ((continuous_id.inv.mul continuous_const).mul continuous_id)
  refine (continuous_finsum hc hf).congr ?_
  intro g
  exact (tsum_eq_finsum (f := fun x => v x g) (hf.point_finite g)).symm.trans
    (projectedClassKernel_mk hs hΔ hp hz u D g).symm

variable [T2Space (LeftQuotient Δ)] [MeasurableSpace (LeftQuotient Δ)] [BorelSpace (LeftQuotient Δ)]
  (ν : Measure (LeftQuotient Δ)) [IsFiniteMeasureOnCompacts ν]

/-- A fixed finite set containing the support suffices for every compact cutoff. -/
theorem kpProjectedPeriod_eq_sum (u : C_c(G, ℂ)) {S : Finset (ConjClasses A)}
    (hS : rationalClassSupport σ u ⊆ S) {B : Set (LeftQuotient Δ)} (hB : IsCompact B) :
    kpProjectedPeriod p Γ Δ hm hs ν u B = ∑ D ∈ S, projectedClassPeriod Δ p hs σ ν u B D := by
  unfold kpProjectedPeriod projectedClassPeriod
  rw [← integral_finsetSum _ (fun D _ =>
    (continuous_projectedClassKernel hs hi hΓ hΔ hp hz ho u D).continuousOn.integrableOn_compact
      (μ := ν) hB)]
  apply integral_congr_ae
  filter_upwards with q
  obtain ⟨x,rfl⟩ := kpPeriodProjection.surjective p Γ Δ hm hs q
  rw [← (hasSum_projectedClassKernel hs hi hΓ hΔ hp hz hm u _).tsum_eq]
  apply tsum_eq_sum
  intro D hD
  rw [projectedClassKernel_projection hs hΔ hp hz hm]
  exact rationalClassKernel_eq_zero Γ σ u (fun h => hD (hS h)) x

end Langlands.KazhdanPatterson.RankTwoMoments
