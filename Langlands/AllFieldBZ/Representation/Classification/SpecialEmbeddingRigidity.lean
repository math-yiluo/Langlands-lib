import Langlands.AllFieldBZ.Representation.Classification.SpecialEmbeddingShuffle
import Mathlib.Algebra.Order.Chebyshev

/-! Opposite monotonicities force rigidity of shuffles between ordered products. -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.AllFieldBZ.Classification.SpecialEmbedding

open LocalFieldPackage.TopologicalData
open Langlands.Classification.SegmentProductCuspidalEmbedding (ofFn_multiset_eq_sum)

universe uF uV
variable {F : LocalFieldPackage.{uF}} {T : F.TopologicalData} {n : ℕ}

private def avg (d : T.SegmentProductDatum.{uV,uF} n) (p : Pos d) := mean (d.segments p.1)
private def val (d : T.SegmentProductDatum.{uV,uF} n) (p : Pos d) := score (down (d.segments p.1) p.2)
private def energy (d : T.SegmentProductDatum.{uV,uF} n) := ∑ p, (avg d p)^2

private theorem energy_eq (d : T.SegmentProductDatum.{uV,uF} n) :
    energy d = ∑ p, val d p * avg d p := by
  unfold energy
  rw [Fintype.sum_sigma, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [avg,val,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← Finset.sum_mul,sum_down]
  ring

private theorem row_le (Δ : Segment.{uV,uF} T) (b : Fin Δ.length → ℝ) (hb : Antitone b) :
    ∑ i, score (down Δ i) * b i ≤ ∑ i, mean Δ * b i := by
  have h := ((score_down Δ).monotone.antivary hb).card_mul_sum_le_sum_mul_sum
  rw [Fintype.card_fin, sum_down, mul_assoc] at h
  rw [← Finset.mul_sum]
  exact le_of_mul_le_mul_left h (by exact_mod_cast Δ.length_pos)

private theorem energy_bound (d e : T.SegmentProductDatum.{uV,uF} n) (he : Ordered e)
    (f : Pos d ≃ Pos e) (hf : ∀ p, down (d.segments p.1) p.2 = down (e.segments (f p).1) (f p).2)
    (hm : ∀ j, Monotone (fun k => (f ⟨j,k⟩).1)) :
    energy e + ∑ p, (avg d p - avg e (f p))^2 ≤ energy d := by
  have h : energy e ≤ ∑ p, avg d p * avg e (f p) := by
    rw [energy_eq, ← Equiv.sum_comp f (fun p => val e p * avg e p)]
    have hv (p : Pos d) : val e (f p) = val d p := congrArg score (hf p).symm
    simp only [hv]
    rw [Fintype.sum_sigma, Fintype.sum_sigma]
    exact Finset.sum_le_sum fun j _ => row_le (d.segments j) (fun k => avg e (f ⟨j,k⟩))
      (fun _ _ hkl => he (hm j hkl))
  have heq : ∑ p, (avg d p - avg e (f p))^2 =
      energy d - 2 * (∑ p, avg d p * avg e (f p)) + energy e := by
    unfold energy
    rw [← Equiv.sum_comp f (fun p => (avg e p)^2), Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  linarith

private theorem le_energy {d e : T.SegmentProductDatum.{uV,uF} n} (he : Ordered e)
    (h : Shuffle d e) : energy e ≤ energy d := by
  obtain ⟨f,hf,hm⟩ := h
  exact (le_add_of_nonneg_right (Finset.sum_nonneg fun p _ => sq_nonneg _)).trans
    (energy_bound d e he f hf hm)

/-- The multiset of pairs of segment mean and cuspidal class. -/
private def tags (a : Multisegment.{uV,uF} T) : Multiset (ℝ × CuspidalDatum.{uV,uF} T) :=
  (a.map (fun Δ => Δ.cuspidalContent.map (Prod.mk (mean Δ)))).sum

private theorem tags_eq (d : T.SegmentProductDatum.{uV,uF} n) :
    tags d.multisegment = ∑ p : Pos d,
      ({(avg d p, down (d.segments p.1) p.2)} : Multiset _) := by
  simp only [tags, SegmentProductDatum.multisegment, Multiset.map_coe, List.map_ofFn,
    Multiset.sum_coe, List.sum_ofFn, Function.comp_apply, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Segment.cuspidalContent, Multiset.map_coe, List.map_ofFn, ofFn_multiset_eq_sum]
  exact (Equiv.sum_comp Fin.revPerm (fun k : Fin (d.segments j).length =>
    ({(mean (d.segments j), (d.segments j).member k)} : Multiset _))).symm

private theorem tags_shuffle {d e : T.SegmentProductDatum.{uV,uF} n}
    (hd : Ordered d) (he : Ordered e) (h : Shuffle d e) (h' : Shuffle e d) :
    tags d.multisegment = tags e.multisegment := by
  obtain ⟨f,hf,hm⟩ := h
  have hs : ∑ p, (avg d p - avg e (f p))^2 ≤ 0 := by
    linarith [energy_bound d e he f hf hm, le_energy hd h']
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun p _ => sq_nonneg _)).mp
    (le_antisymm hs (Finset.sum_nonneg fun p _ => sq_nonneg _))
  rw [tags_eq, tags_eq]
  refine Fintype.sum_equiv f _ _ fun p => ?_
  have heq := sub_eq_zero.mp (sq_eq_zero_iff.mp (h0 p (Finset.mem_univ _)))
  rw [heq, hf p]

private theorem mem_tags (a : Multisegment.{uV,uF} T) (r : ℝ) (ρ : CuspidalDatum.{uV,uF} T) :
    (r,ρ) ∈ tags a ↔ ∃ Δ ∈ a, mean Δ = r ∧ ρ ∈ Δ.cuspidalContent := by
  induction a using Multiset.induction_on with
  | empty => simp [tags]
  | cons Δ a ih =>
    rw [show tags (Δ ::ₘ a) = Δ.cuspidalContent.map (Prod.mk (mean Δ)) + tags a from by simp [tags],
      Multiset.mem_add, ih]
    simp only [Multiset.mem_map, Prod.mk.injEq, Multiset.mem_cons]
    constructor
    · rintro (⟨_,h,h',rfl⟩ | ⟨Γ,h,h'⟩)
      · exact ⟨Δ,.inl rfl,h',h⟩
      · exact ⟨Γ,.inr h,h'⟩
    · rintro ⟨Γ,rfl|h,h',h''⟩
      · exact .inl ⟨ρ,h'',h',rfl⟩
      · exact .inr ⟨Γ,h,h',h''⟩

private theorem base_tag {a : Multisegment.{uV,uF} T} {Δ : Segment.{uV,uF} T} (h : Δ ∈ a) :
    (mean Δ,Δ.base) ∈ tags a := by
  apply (mem_tags ..).mpr
  refine ⟨Δ,h,rfl,?_⟩
  rw [Segment.mem_cuspidalContent]
  exact ⟨0,Δ.length_pos,Δ.member_zero⟩

private theorem same_segment {Δ Γ : Segment.{uV,uF} T} (h : mean Γ = mean Δ)
    (hb : Δ.base ∈ Γ.cuspidalContent) (hle : score Γ.base ≤ score Δ.base) : Γ = Δ := by
  obtain ⟨k,hk,hk'⟩ := (Γ.mem_cuspidalContent _).mp hb
  have hs := score_member Γ ⟨k,hk⟩
  change score (Γ.member k) = score Γ.base + (k : ℝ) * Real.log (Langlands.AllFieldBZ.Classification.SegmentFullJacquet.uniformizerAbs T) at hs
  rw [hk'] at hs
  have hneg := Real.log_neg (Langlands.AllFieldBZ.Classification.SegmentFullJacquet.uniformizerAbs_pos T)
    (Langlands.AllFieldBZ.Classification.SegmentFullJacquet.uniformizerAbs_lt_one T)
  have hk0 : k = 0 := by
    by_contra hk0
    have hp : 0 < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
    linarith [mul_neg_of_pos_of_neg hp hneg]
  rw [hk0,Γ.member_zero] at hk'
  unfold mean at h
  rw [hk'] at h
  have heq := mul_right_cancel₀ hneg.ne (add_left_cancel h)
  have hl : Γ.length = Δ.length := by
    exact_mod_cast (show (Γ.length : ℝ) = Δ.length by linarith)
  cases Γ
  cases Δ
  congr

private theorem tags_injective : Function.Injective (tags.{uF,uV} (T := T)) := by
  classical
  intro a
  induction a using Multiset.strongInductionOn with
  | _ a ih =>
    intro b h
    by_cases hab : (a + b).toFinset.Nonempty
    · obtain ⟨Δ,hΔ,hmax⟩ := Finset.exists_max_image (a + b).toFinset (fun Γ => score Γ.base) hab
      have hm : ∀ Γ ∈ a + b, score Γ.base ≤ score Δ.base := fun Γ hΓ =>
        hmax Γ (Multiset.mem_toFinset.mpr hΓ)
      have both : Δ ∈ a ∧ Δ ∈ b := by
        rcases Multiset.mem_add.mp (Multiset.mem_toFinset.mp hΔ) with ha | hb
        · obtain ⟨Γ,hΓ,h',hb⟩ := (mem_tags b _ _).mp (h ▸ base_tag ha : (mean Δ,Δ.base) ∈ tags b)
          exact ⟨ha,same_segment h' hb (hm Γ (Multiset.mem_add.mpr (.inr hΓ))) ▸ hΓ⟩
        · obtain ⟨Γ,hΓ,h',ha⟩ := (mem_tags a _ _).mp (h.symm ▸ base_tag hb : (mean Δ,Δ.base) ∈ tags a)
          exact ⟨same_segment h' ha (hm Γ (Multiset.mem_add.mpr (.inl hΓ))) ▸ hΓ,hb⟩
      obtain ⟨a',rfl⟩ := Multiset.exists_cons_of_mem both.1
      obtain ⟨b',rfl⟩ := Multiset.exists_cons_of_mem both.2
      have he : tags a' = tags b' := by simpa [tags] using h
      rw [ih a' (Multiset.lt_cons_self ..) he]
    · simp at hab
      exact hab.1.trans hab.2.symm

theorem rigid {d e : T.SegmentProductDatum.{uV,uF} n} (hd : Ordered d) (he : Ordered e)
    (h : Shuffle d e) (h' : Shuffle e d) : d.multisegment = e.multisegment :=
  tags_injective (tags_shuffle hd he h h')

end Langlands.AllFieldBZ.Classification.SpecialEmbedding
