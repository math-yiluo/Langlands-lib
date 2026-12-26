import Langlands.Endoscopy.Archimedean.PaleyWienerTranslation
import Mathlib.Analysis.Calculus.FDeriv.Affine

/-! # Paley–Wiener estimates under translation and reindexing -/

noncomputable section
open scoped NNReal

namespace Langlands.Endoscopy.Archimedean.PW

namespace AffineChange

variable {I J : Type*} {P : Data I} {Q : Data J} (A : AffineChange P Q)

theorem weight_le (r : ℝ) (N : ℕ) (j : J) (w : Parameter (Q.dim j)) :
    weight r (Q.size j) N w ≤
      (1 + (A.bound : ℝ)) ^ N * weight r (P.size (A.index j)) N (A.arg j w) := by
  have hw : ‖w‖ ≤ ‖A.arg j w‖ + ‖A.arg j 0‖ := by
    have h := dist_triangle (A.arg j w) 0 (A.arg j 0)
    rwa [(A.arg j).dist_map, dist_zero_right, dist_zero_right, dist_zero_left] at h
  have hs := neg_le_abs ((P.size (A.index j) : ℝ) - Q.size j)
  have hle : 1 + (Q.size j : ℝ) + ‖w‖ ≤
      (1 + (A.bound : ℝ)) * (1 + (P.size (A.index j) : ℝ) + ‖A.arg j w‖) := by
    have hn : 0 ≤ (A.bound : ℝ) * ((P.size (A.index j) : ℝ) + ‖A.arg j w‖) := by positivity
    linarith only [hw, hs, A.change_le j, hn]
  unfold weight
  rw [A.real_norm, ← mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hle N)
    (Real.exp_pos _).le

theorem weighted_le {r K : ℝ} {N : ℕ} {f : P.Family}
    (hf : ∀ i w, weight r (P.size i) N w * ‖f i w‖ ≤ K) (j : J) (w : Parameter (Q.dim j)) :
    weight r (Q.size j) N w * ‖A.raw f j w‖ ≤ (1 + (A.bound : ℝ)) ^ N * K := by
  refine (mul_le_mul_of_nonneg_right (A.weight_le r N j w) (norm_nonneg _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf (A.index j) (A.arg j w)) (by positivity)

theorem full {r : ℝ} {f : P.Family} (hf : P.Full r f) : Q.Full r (A.raw f) := by
  constructor
  · intro j
    exact (hf.1 (A.index j)).comp
      (A.arg j).toAffineIsometry.toContinuousAffineMap.differentiable
  · intro N
    obtain ⟨K, hK, h⟩ := hf.2 N
    exact ⟨_, mul_nonneg (by positivity) hK, A.weighted_le h⟩

/-- The map at a fixed radius. -/
def stageMap (r : Radius) : P.Stage r →ₗ[ℂ] Q.Stage r :=
  (A.raw.comp (P.readStage r)).codRestrict (Q.stage r) (fun f => A.full (P.readStage_full f))

theorem seminorm_le (r : Radius) (N : ℕ) (f : P.Stage r) :
    Q.seminorms r Set.univ N (A.stageMap r f) ≤
      (1 + (A.bound : ℝ)) ^ N * P.seminorms r Set.univ N f := by
  refine Q.seminorm_le r Set.univ N _ (mul_nonneg (by positivity) (apply_nonneg _ _)) ?_
  rintro ⟨j, w⟩ _
  exact A.weighted_le (r := r) (N := N) (f := P.readStage r f)
    (fun i v => P.point_le r Set.univ N ⟨i, v⟩ (Set.mem_univ _) f) j w

theorem continuous_stageMap (r : Radius) : Continuous (A.stageMap r) := by
  apply WithSeminorms.continuous_of_isBounded (P.withSeminorms r) (Q.withSeminorms r)
  intro N
  refine ⟨{N}, (1 + A.bound) ^ N, ?_⟩
  rw [Finset.sup_singleton]
  intro f
  simp only [smul_apply, NNReal.smul_def, smul_eq_mul, NNReal.coe_pow, NNReal.coe_add,
    NNReal.coe_one]
  exact A.seminorm_le r N f

theorem actsOnStage (r : Radius) : A.ActsOnStage r :=
  ⟨⟨A.stageMap r, A.continuous_stageMap r⟩, fun f => ⟨rfl, fun N => A.seminorm_le r N f⟩⟩

/-- Pullback on the locally convex inductive limit. -/
def map : P.Space →L[ℂ] Q.Space := by
  have hm : ∀ f : P.Space, A.raw (P.read f) ∈ Q.space := by
    intro f
    obtain ⟨r, hr⟩ := (show ↥P.space from f).property
    exact ⟨r, A.full hr⟩
  let L : P.Space →ₗ[ℂ] Q.Space := (A.raw.comp P.read).codRestrict Q.space hm
  exact ⟨L, (P.continuous_iff L).2 fun r =>
    (Q.continuous_incl r).comp (A.continuous_stageMap r)⟩

theorem raw_injective (ha : Function.Surjective A.index) : Function.Injective A.raw := by
  intro f g h
  funext i w
  obtain ⟨j, rfl⟩ := ha i
  obtain ⟨v, rfl⟩ := (A.arg j).surjective w
  exact congrFun (congrFun h j) v

private theorem inverse_slice (ha : Function.Surjective A.index) (i : I) :
    ∃ (j : J) (u : Parameter (P.dim i) ≃ᵃⁱ[ℂ] Parameter (Q.dim j)),
      A.index j = i ∧ (∀ w, ‖realPart (u w)‖ = ‖realPart w‖) ∧
      |(Q.size j : ℝ) - P.size i| + ‖u 0‖ ≤ A.bound ∧
      ∀ (f : P.Family) w, A.raw f j (u w) = f i w := by
  obtain ⟨j, rfl⟩ := ha i
  refine ⟨j, (A.arg j).symm, rfl, ?_, ?_, ?_⟩
  · intro w
    simpa only [AffineIsometryEquiv.apply_symm_apply] using
      (A.real_norm j ((A.arg j).symm w)).symm
  · have he := (A.arg j).dist_map ((A.arg j).symm 0) 0
    rw [AffineIsometryEquiv.apply_symm_apply, dist_zero_left, dist_zero_right] at he
    rw [← he, abs_sub_comm]
    exact A.change_le j
  · intro f w
    change f (A.index j) (A.arg j ((A.arg j).symm w)) = _
    rw [AffineIsometryEquiv.apply_symm_apply]

theorem exists_inverse (ha : Function.Bijective A.index) :
    ∃ B : AffineChange Q P, B.bound = A.bound ∧
      Function.LeftInverse B.raw A.raw ∧ Function.RightInverse B.raw A.raw := by
  choose j u hj hr hb hi using A.inverse_slice ha.2
  let B : AffineChange Q P := ⟨j, u, hr, A.bound, hb⟩
  have hl : Function.LeftInverse B.raw A.raw := fun f => funext fun i => funext (hi i f)
  have hs : Function.Surjective B.index :=
    fun k => ⟨A.index k, ha.1 (hj (A.index k))⟩
  exact ⟨B, rfl, hl, fun g => B.raw_injective hs (hl (B.raw g))⟩

theorem leftInverse (B : AffineChange Q P) (h : Function.LeftInverse B.raw A.raw) :
    Function.LeftInverse B.map A.map := fun f => Subtype.ext (h (P.read f))

end AffineChange

theorem paleyWienerTranslation : PaleyWienerTranslationStatement := by
  intro I J P Q A hA
  obtain ⟨B, hb, hl, hr⟩ := A.exists_inverse hA
  exact ⟨B, hb, hl, hr, fun r => ⟨A.actsOnStage r, B.actsOnStage r⟩,
    ContinuousLinearEquiv.equivOfInverse A.map B.map (A.leftInverse B hl) (B.leftInverse A hr),
    fun _ => rfl, fun _ => rfl⟩

end Langlands.Endoscopy.Archimedean.PW
