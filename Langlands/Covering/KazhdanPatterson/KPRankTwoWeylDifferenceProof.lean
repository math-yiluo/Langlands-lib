import Langlands.Covering.KazhdanPatterson.KPRankTwoWeylDifferenceIntegral
import Langlands.Covering.KazhdanPatterson.KPJointSpectralAsymptotic
import Langlands.Covering.KazhdanPatterson.KPSignedPacketMomentProof

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open MeasureTheory Filter Topology
namespace Langlands.KazhdanPatterson
open RankTwoMoments
namespace RankTwoMoments.WeylDifference

variable {W J A : Type} {w : W}
local notation "Words" => List (W × ℕ × ℤ)
variable {B T : List (W × ℕ × ℤ) → ℂ} {F G : ℝ → List (W × ℕ × ℤ) → ℂ} {n : ℂ}

theorem insert_line (w : W) (h : LineTrace B) : LineTrace (insertAt w B) := by
  obtain ⟨I,v,d,hv,hd,hs,he⟩ := h
  have hp := SeriesIntegrable.of_norm hd hs
  have hq := weight_series hv w hp
  have hB : B = fun l => lineSum (fun i t => word l (v i t) * d i t) :=
    funext fun l => (he l).tsum_eq.symm
  refine ⟨I,v,_,hv,hq.2,hq.norm_summable,fun l => ?_⟩
  rw [hB, weighted_sum w hv hp l]
  exact (hq.word_mul hv l).hasSum

/-- Compare the two constant terms after insertion of the same polynomial. -/
theorem compare_insert (hf : KPWeylLineExpansion w F) (hg : KPWeylLineExpansion w G)
    (hb : LineTrace B) (hc : ∀ l, ∃ a : ℂ, Tendsto (fun R : ℝ =>
      F R l - n * G R l - (R : ℂ) * a) atTop (𝓝 (B l - T l))) :
    LineTrace (insertAt w T) := by
  have hn : LineAsymptotic atTop id (fun R l => n * insertAt w (G R) l) := by
    obtain ⟨t,ht,h⟩ := limit hg
    refine ⟨_,ht.scale n,fun l => ?_⟩
    obtain ⟨b,hb⟩ := h l
    exact ⟨n*b,(hb.const_mul n).congr' (Eventually.of_forall fun R => by ring)⟩
  have hbal (l : Words) : ∃ a : ℂ, Tendsto (fun R : ℝ =>
      (insertAt w T l + insertAt w (F R) l) - (insertAt w B l + n * insertAt w (G R) l) -
      (R : ℂ) * a) atTop (𝓝 0) := by
    obtain ⟨a,ha⟩ := hc ((w,4,-2) :: l)
    obtain ⟨b,hb'⟩ := hc ((w,2,-1) :: l)
    obtain ⟨c,hc'⟩ := hc l
    have h := (((ha.sub (hb'.const_mul 8)).add (hc'.const_mul 16)).add_const
      (insertAt w T l - insertAt w B l))
    refine ⟨a - 8 * b + 16 * c, ?_⟩
    convert h using 2 <;> unfold insertAt <;> ring
  obtain ⟨t,u,ht,hu,h⟩ := compare_of_cutoff (r := id) (l := (atTop : Filter ℝ)) (W := W)
    tendsto_id (T := insertAt w T) (G := fun _ => insertAt w T)
    (U := insertAt w B) (O := fun _ => insertAt w B)
    (fun _ => tendsto_const_nhds) (fun _ => tendsto_const_nhds) (limit hf) hn hbal
  have he : insertAt w T = fun l => insertAt w B l - (t l - u l) := by
    funext l
    linear_combination h l
  rw [he]
  exact (insert_line w hb).sub (ht.sub hu)

theorem weight_ne_zero {z : Pair} (hz : z 0 ≠ z 1) : weight z ≠ 0 := by
  have h : (z 0 : ℂ) - (z 1 : ℂ) ≠ 0 := sub_ne_zero.mpr (fun e => hz (Units.ext e))
  have he : (trace z ^ 2 * det z ^ (-1 : ℤ) - 4) * det z = ((z 0 : ℂ) - (z 1 : ℂ))^2 := by
    rw [zpow_neg_one, sub_mul, mul_assoc, inv_mul_cancel₀ (det_ne_zero z)]
    unfold trace det
    ring
  exact pow_ne_zero _ (left_ne_zero_of_mul (he.symm ▸ pow_ne_zero 2 h))

/-- Normalize the multiplier so it is one throughout the prescribed fibre. -/
theorem moment (ht : LineTrace (insertAt w T)) {z : J → W → Pair} {e : J → ℂ}
    {y : W → Pair} {i : A → J} (hz : KPDiscreteWordSum z e T) (hy : ∀ p, Hermitian (y p))
    (hw : y w 0 ≠ y w 1) (hi : KPDiscreteWordFibre z e y i) : KPDiscreteHeckeMoment W (e ∘ i) := by
  let r := (weight (y w))⁻¹
  let f := fun j => r * (weight (z j w) * e j)
  have hs (j) (hj : f j ≠ 0) : e j ≠ 0 := fun he => hj (by simp [f,he])
  have hf : KPDiscreteWordSum z f (fun l => r * insertAt w T l) := by
    obtain ⟨⟨R,hR⟩,he⟩ := hz
    refine ⟨⟨R,fun j hj => hR j (hs j hj)⟩,fun l => ?_⟩
    refine ((((he ((w,4,-2) :: l)).sub ((he ((w,2,-1) :: l)).mul_left 8)).add
      ((he l).mul_left 16)).mul_left r).congr_fun fun j => ?_
    symm
    change r * insertAt w (fun u => word u (z j) * e j) l = word l (z j) * f j
    rw [word_weight, mul_left_comm]
  have hi' : KPDiscreteWordFibre z f y i := ⟨hi.1,fun j hj => hi.2 j (hs j hj)⟩
  have he : e ∘ i = f ∘ i := by
    funext k
    by_cases hk : e (i k) = 0
    · simp [f,hk]
    obtain ⟨h₁,h₂⟩ := (hi.2 _ hk).mp ⟨k,rfl⟩ w
    have heq : weight (z (i k) w) = weight (y w) := by unfold weight; rw [h₁,h₂]
    simp only [Function.comp_apply, f, r, heq, inv_mul_cancel_left₀ (weight_ne_zero hw)]
  rw [he]
  exact hf.moment w hy (ht.scale r) hi'

end RankTwoMoments.WeylDifference
open RankTwoMoments.WeylDifference

/-- Finite differences of whole Weyl diagonals give continuous limits after
insertion and isolate the signed moments at every fibre with distinct roots. -/
theorem kpRankTwoWeylDifference : KPRankTwoWeylDifferenceStatement := by
  intro W w _words F hf
  refine ⟨limit hf, ?_⟩
  intro G n B T hg hb hc J A z e y i hz hy hw hi
  exact moment (compare_insert hf hg hb hc) hz hy hw hi

end Langlands.KazhdanPatterson
