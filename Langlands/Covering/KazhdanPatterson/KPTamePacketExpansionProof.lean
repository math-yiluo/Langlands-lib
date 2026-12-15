import Langlands.Covering.KazhdanPatterson.KPTamePacketExpansionStatement
import Langlands.Covering.KazhdanPatterson.KPSignedPacketMomentProof
import Langlands.Covering.KazhdanPatterson.KPTameCommonPairProof
import Langlands.Covering.KazhdanPatterson.KPTamePairExpansionProof
import Langlands.Covering.KazhdanPatterson.KPTraceFibreLift

noncomputable section

set_option autoImplicit false
set_option Elab.async false

namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Langlands.Global NumberField IsDedekindDomain KTheory
open GlobalClassFieldTheory.Reciprocity Langlands.Analysis Langlands.Analysis.OperatorIdeals
open RankTwoMoments KPTraceCoverData

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

private theorem mem_of_le_packet_span {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {A B : Set (Submodule ℂ E)} (hAB : A ⊆ B) (ho : B.Pairwise (fun X Y => X ⟂ Y))
    {X : Submodule ℂ E} (hx : X ∈ B) (hn : X ≠ ⊥) (hs : X ≤ (sSup A).topologicalClosure) :
    X ∈ A := by
  by_contra h
  have hl : (sSup A).topologicalClosure ≤ Xᗮ := by
    refine Submodule.topologicalClosure_minimal _ (sSup_le fun Y hy => ?_) X.isClosed_orthogonal
    exact (ho (hAB hy) hx (fun he => h (he ▸ hy))).le
  exact hn (eq_bot_mono (le_inf le_rfl (hs.trans hl)) X.inf_orthogonal_eq_bot)

set_option maxHeartbeats 9000000 in
/-- Outside a fixed finite set the chosen family is precisely the fibre of
trace and determinant on all nonzero terms in the central sector. -/
theorem kpTamePacketExpansion : KPTamePacketExpansionStatement := by
  intro K _ _ _ n _ hζ C V W σ₀ hv top ν hν hfin G S tg htg t₂ sc ms bs μ hμ F ϖ q
    j hc U hU f π P t Y hY hfix common
  obtain ⟨⟨z,hz⟩,hexp⟩ := kpTamePairExpansion K n hζ C V hv hν μ
  have hy (w : W) := (hz Y ⟨hY,hfix⟩ w).2
  refine ⟨z, fun w => (hy w).1, ?_⟩
  intro Ω packet A hA ho hs
  obtain ⟨B,hAB,hB,horth,hd⟩ := exists_orthogonal_irreducible_family_superset π
    (fun g x => (kpL2RightTranslate ν hν g).norm_map x) A (fun _ h => (hA h).1.2) ho
  obtain ⟨hsupp,hw⟩ := hexp z hz hB horth hd
  refine ⟨B,hAB,hB,horth,hd,?_⟩
  intro T hT hcT
  refine ⟨hw.wordSum hT, Subtype.val_injective, ?_⟩
  intro X hn
  obtain ⟨hx,hg⟩ := hsupp ⟨X,T,hT,hn⟩
  have hm (w : W) : (RankTwoMoments.trace (z X w) = RankTwoMoments.trace (z Y w) ∧
      det (z X w) = det (z Y w)) ↔ common X w := by
    have he := kpTameCommonPair K n hζ C w.val (hv w) hν (μ w) Y X hY hg.1 (hfix w)
      (hg.2 w) (z Y w) (z X w) (hy w) (hz X hg w).2
    exact (and_congr eq_comm eq_comm).trans he
  constructor
  · rintro ⟨i,rfl⟩ w
    exact (hm w).mpr ((hA i.property).2.2 w)
  · intro hall
    have hpack : X ∈ packet := ⟨hg.1, kpDiscreteTraceWeight_central hcT hg.1 hn,
      fun w => (hm w).mp (hall w)⟩
    exact ⟨⟨X, mem_of_le_packet_span hAB horth hx hg.1.2.2.1 (hs X hpack)⟩,rfl⟩

end Langlands.KazhdanPatterson
