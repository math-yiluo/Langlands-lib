import Langlands.Endoscopy.Archimedean.PaleyWienerChange

/-! # Bounded changes of coordinates on Paley–Wiener families -/

noncomputable section
open scoped NNReal

namespace Langlands.Endoscopy.Archimedean.PW
namespace Rows

variable {I J : Type*} {P : Data I} {Q : Data J} (A : Rows P Q)

theorem differentiable_transport {m n : ℕ} (h : m = n) {f : Parameter m → ℂ}
    (hf : Differentiable ℂ f) : Differentiable ℂ (transport h f) := by
  subst n
  exact hf

theorem weight_transport {m n : ℕ} (h : m = n) {f : Parameter m → ℂ}
    {r : ℝ} {d : ℝ≥0} {N : ℕ} {K : ℝ} (hf : ∀ w, weight r d N w * ‖f w‖ ≤ K) :
    ∀ w, weight r d N w * ‖transport h f w‖ ≤ K := by
  subst n
  exact hf

/-- A uniform estimate on the input functions passes to every output function. -/
theorem weighted_le {r : ℝ} {N : ℕ} {K : ℝ} (hK : 0 ≤ K) {f : P.Family}
    (hf : ∀ i w, weight r (P.size i) N w * ‖f i w‖ ≤ K) (j : J) (w : Parameter (Q.dim j)) :
    weight r (Q.size j) N w * ‖A.raw f j w‖ ≤ (A.width : ℝ) * A.bound * K := by
  let u : ↥(A.row j) → ℂ := fun i =>
    A.coeff j i • transport (A.dim_eq j i i.property) (f i) w
  have heq : A.raw f j w = ∑ i, u i := by
    simp only [raw, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply, u]
  rw [heq]
  refine le_trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (weight_nonneg _ _ _ _)) ?_
  rw [Finset.mul_sum]
  refine le_trans (Finset.sum_le_card_nsmul _ _ (A.bound * K : ℝ) ?_) ?_
  · intro i _
    dsimp only [u]
    rw [norm_smul, mul_left_comm, ← A.size_eq j i i.property]
    exact mul_le_mul (A.norm_le j i i.property)
      (weight_transport (A.dim_eq j i i.property) (hf i) w)
      (mul_nonneg (weight_nonneg _ _ _ _) (norm_nonneg _)) A.bound.property
  · rw [nsmul_eq_mul, mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg A.bound.property hK)
    simpa using (Nat.cast_le (α := ℝ)).2 (A.card_le j)

theorem full {r : ℝ} {f : P.Family} (hf : P.Full r f) : Q.Full r (A.raw f) := by
  constructor
  · intro j
    exact Differentiable.sum (fun (i : A.row j) _ =>
      (differentiable_transport (A.dim_eq j i i.property) (hf.1 i)).const_smul (A.coeff j i))
  · intro N
    obtain ⟨K, hK, hk⟩ := hf.2 N
    exact ⟨_, mul_nonneg (mul_nonneg (Nat.cast_nonneg _) A.bound.property) hK,
      A.weighted_le hK hk⟩

/-- Restrict the formula without enlarging the exponential type. -/
def stageMap (r : Radius) : P.Stage r →ₗ[ℂ] Q.Stage r :=
  (A.raw.comp (P.readStage r)).codRestrict (Q.stage r) (fun f => A.full (P.readStage_full f))

theorem seminorm_le (r : Radius) (N : ℕ) (f : P.Stage r) :
    Q.seminorms r Set.univ N (A.stageMap r f) ≤
      (A.width : ℝ) * A.bound * P.seminorms r Set.univ N f := by
  have h := apply_nonneg (P.seminorms r Set.univ N) f
  apply Q.seminorm_le r Set.univ N _ (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) A.bound.property) h)
  rintro ⟨j,w⟩ _
  exact A.weighted_le (r := r) (N := N) (f := P.readStage r f) h
    (fun i v => P.point_le r Set.univ N ⟨i,v⟩ (Set.mem_univ _) f) j w

theorem continuous_stageMap (r : Radius) : Continuous (A.stageMap r) := by
  apply WithSeminorms.continuous_of_isBounded (P.withSeminorms r) (Q.withSeminorms r)
  intro N
  refine ⟨{N}, (A.width : ℝ≥0) * A.bound, ?_⟩
  rw [Finset.sup_singleton]
  intro f
  simp only [smul_apply, NNReal.smul_def, smul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast]
  exact A.seminorm_le r N f

theorem actsOnStage (r : Radius) : A.ActsOnStage r :=
  ⟨⟨A.stageMap r, A.continuous_stageMap r⟩, fun f => ⟨rfl, fun N => A.seminorm_le r N f⟩⟩

/-- Change coordinates on the locally convex inductive limit. -/
def map : P.Space →L[ℂ] Q.Space := by
  have hm : ∀ f : P.Space, A.raw (P.read f) ∈ Q.space := by
    intro f
    obtain ⟨r,hr⟩ := (show ↥P.space from f).property
    exact ⟨r, A.full hr⟩
  let L : P.Space →ₗ[ℂ] Q.Space := (A.raw.comp P.read).codRestrict Q.space hm
  exact ⟨L, (P.continuous_iff L).2 fun r =>
    (Q.continuous_incl r).comp (A.continuous_stageMap r)⟩

theorem leftInverse (B : Rows Q P) (h : Function.LeftInverse B.raw A.raw) :
    Function.LeftInverse B.map A.map := fun f => Subtype.ext (h (P.read f))

end Rows

theorem paleyWienerChange : PaleyWienerChangeStatement := by
  intro I J P Q A B h₁ h₂
  exact ⟨fun r => ⟨A.actsOnStage r, B.actsOnStage r⟩,
    ContinuousLinearEquiv.equivOfInverse A.map B.map (A.leftInverse B h₁) (B.leftInverse A h₂),
    fun _ => rfl, fun _ => rfl⟩

end Langlands.Endoscopy.Archimedean.PW
