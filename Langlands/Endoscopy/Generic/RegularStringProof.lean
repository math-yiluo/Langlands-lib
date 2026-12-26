import Langlands.Endoscopy.Generic.RegularString
import Langlands.Endoscopy.Generic.SplitLowerRankProof
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # The terminal line and the Gram matrix of a weight string -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Module Module.End
open scoped _root_.Matrix
namespace RegularString
variable {F : Type} [Field F] {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem rank_bound {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (f : Module.End F V) (n : ℕ) (hd : finrank F V = n+1 ∨ (0 < n ∧ finrank F V = n+2))
    (h : f ^ (n+1) = 0) (hn : f ^ n ≠ 0) : finrank F (LinearMap.range (f ^ n)) ≤ 1 := by
  have hs (i : ℕ) (hi : i < n) :
      finrank F (LinearMap.ker (f ^ i)) < finrank F (LinearMap.ker (f ^ (i+1))) := by
    apply Submodule.finrank_lt_finrank_of_lt
    refine lt_of_le_of_ne ?_ ?_
    · rw [pow_succ']
      exact LinearMap.ker_le_ker_comp (f ^ i) f
    intro he
    have ht := Module.End.ker_pow_constant he (n+1-i)
    rw [show i + (n+1-i) = n+1 by omega,h,LinearMap.ker_zero] at ht
    exact hn (pow_eq_zero_of_le hi.le (LinearMap.ker_eq_top.mp ht))
  have hi (i j : ℕ) (hij : i ≤ j) (hj : j ≤ n) :
      finrank F (LinearMap.ker (f ^ i)) + (j-i) ≤ finrank F (LinearMap.ker (f ^ j)) := by
    induction j, hij using Nat.le_induction with
    | base => simp
    | succ j hj' ih =>
      have := hs j hj
      specialize ih (by omega)
      omega
  have hr := (f ^ n).finrank_range_add_finrank_ker
  rcases hd with he|⟨hp,he⟩
  · have := hi 0 n (by omega) le_rfl
    omega
  · have hk := SplitLowerRank.large_kernel f (n+1) (by omega) h
    have hh := hi 1 n hp le_rfl
    rw [pow_one] at hh
    omega

def pair (σ : F →+* F) (b : Matrix ι ι F) (v w : ι → F) := (σ ∘ v) ⬝ᵥ b *ᵥ w

variable {σ : F →+* F} {b X : Matrix ι ι F}

omit [DecidableEq ι] in
private theorem move (h : (X.map σ)ᵀ * b + b * X = 0) (v w : ι → F) :
    pair σ b (X *ᵥ v) w = -pair σ b v (X *ᵥ w) := by
  have he : σ ∘ (X *ᵥ v) = X.map σ *ᵥ (σ ∘ v) := funext (σ.map_mulVec X v)
  unfold pair
  rw [he, dotProduct_comm, ← Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec,
    eq_neg_of_add_eq_zero_left h, Matrix.neg_mulVec, dotProduct_neg, Matrix.mulVec_mulVec]

private theorem move_pow (h : (X.map σ)ᵀ * b + b * X = 0) (v w : ι → F) (i : ℕ) :
    pair σ b (X ^ i *ᵥ v) w = (-1) ^ i * pair σ b v (X ^ i *ᵥ w) := by
  induction i generalizing w with
  | zero => simp
  | succ i ih =>
    nth_rw 1 [pow_succ' X]
    rw [← Matrix.mulVec_mulVec, move h, ih, Matrix.mulVec_mulVec, ← pow_succ, pow_succ (-1 : F)]
    ring

private theorem terminal {n : ℕ} (hb : IsUnit b) (h : (X.map σ)ᵀ * b + b * X = 0)
    (hr : finrank F (LinearMap.range (X ^ n).mulVecLin) ≤ 1) (v : ι → F)
    (hv : X ^ n *ᵥ v ≠ 0) : pair σ b v (X ^ n *ᵥ v) ≠ 0 := by
  intro hz
  apply hv
  apply Matrix.mulVec_injective_iff_isUnit.mpr hb
  rw [Matrix.mulVec_zero]
  ext i
  let w : ι → F := Pi.single i 1
  have hw : pair σ b w (X ^ n *ᵥ v) = (b *ᵥ (X ^ n *ᵥ v)) i := by
    have he : σ ∘ w = w := by
      ext j
      by_cases hj : j = i <;> simp [w,hj]
    unfold pair
    rw [he]
    simp [w]
  change _ = (0 : F)
  rw [← hw]
  by_contra hn
  let u (z : ι → F) : LinearMap.range (X ^ n).mulVecLin := ⟨X ^ n *ᵥ z,z,rfl⟩
  have hi : LinearIndependent F ![u w,u v] := by
    rw [linearIndependent_fin2]
    refine ⟨fun he => hv (congrArg Subtype.val he), ?_⟩
    intro c he
    have hc : c • (X ^ n *ᵥ v) = X ^ n *ᵥ w := congrArg Subtype.val he
    have hz' : pair σ b (X ^ n *ᵥ w) v = 0 := by
      rw [← hc]
      have ha : σ ∘ (c • (X ^ n *ᵥ v)) = σ c • (σ ∘ (X ^ n *ᵥ v)) := by
        ext j
        simp
      unfold pair
      rw [ha,smul_dotProduct]
      change σ c * pair σ b (X ^ n *ᵥ v) v = 0
      rw [move_pow h,hz,mul_zero,mul_zero]
    rw [move_pow h] at hz'
    exact (mul_ne_zero (by simp) hn) hz'
  have hh := hi.fintype_card_le_finrank
  rw [Fintype.card_fin] at hh
  omega

variable [CharZero F]

omit [DecidableEq ι] in
private theorem orth (h : (X.map σ)ᵀ * b + b * X = 0)
    {v w : ι → F} {j k : ℤ} (hv : X *ᵥ v = (j : F) • v) (hw : X *ᵥ w = (k : F) • w)
    (hne : pair σ b v w ≠ 0) : j + k = 0 := by
  have he := move h v w
  have ha : σ ∘ ((j : F) • v) = (j : F) • (σ ∘ v) := by
    ext i
    simp
  rw [hv,hw] at he
  unfold pair at he
  rw [ha, smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul] at he
  change (j : F) * pair σ b v w = -((k : F) * pair σ b v w) at he
  have hz : ((j : F) + k) * pair σ b v w = 0 := by rw [add_mul,he,neg_add_cancel]
  exact_mod_cast (mul_eq_zero.mp hz).resolve_right hne

end RegularString
open RegularString

theorem regularString : RegularStringStatement := by
  intro F _ _ ι _ _ σ b X H L n hd hb hx hh he hn hxl hhx hhl
  let T : Matrix ι ι F ≃ₐ[F] Module.End F (ι → F) := Matrix.toLinAlgEquiv'
  have h₁ : T X * T L - T L * T X = T H := by rw [← map_mul, ← map_mul, ← map_sub, hxl]
  have h₂ : T H * T X - T X * T H = (2 : F) • T X := by
    rw [← map_mul, ← map_mul, ← map_sub, hhx, map_smul]
  have h₃ : T H * T L - T L * T H = -((2 : F) • T L) := by
    rw [← map_mul, ← map_mul, ← map_sub, hhl, map_neg, map_smul]
  have he' : T X ^ (n+1) = 0 := by rw [← map_pow, he, map_zero]
  have hn' : T X ^ n ≠ 0 := by rw [← map_pow, map_ne_zero_iff T T.injective]; exact hn
  obtain ⟨ht,_⟩ := sl2Weights (T X) (T H) (T L) ⟨n+1,he'⟩ h₁ h₂ h₃
  obtain ⟨k,v,hv,hv'⟩ : ∃ (k : ℤ) (v : ι → F),
      v ∈ (T H).eigenspace (k : F) ∧ (T X ^ n) v ≠ 0 := by
    by_contra! hz
    apply hn'
    apply LinearMap.ker_eq_top.mp
    apply top_unique
    rw [← ht]
    exact iSup_le fun j v hv => LinearMap.mem_ker.mpr (hz j v hv)
  have hr := rank_bound (T X) n (by rw [finrank_pi]; exact hd) he' hn'
  rw [← map_pow] at hv' hr
  have hc := terminal (n := n) hb hx hr v hv'
  have hw (i : ℕ) : H *ᵥ (X ^ i *ᵥ v) = ((k + 2 * (i : ℤ) : ℤ) : F) • (X ^ i *ᵥ v) := by
    change (T H) (T (X ^ i) v) = _ • (T (X ^ i) v)
    rw [map_pow, ← mem_eigenspace_iff]
    induction i with
    | zero => simpa using hv
    | succ i ih =>
      rw [pow_succ', Module.End.mul_apply, Nat.cast_succ,
        show k + 2 * ((i : ℤ) + 1) = k + 2 * i + 2 by ring]
      exact Sl2Weights.raise h₂ _ ih
  have hp (i : ℕ) (hi : pair σ b v (X ^ i *ᵥ v) ≠ 0) : k + (k + 2 * (i : ℤ)) = 0 :=
    orth hh (mem_eigenspace_iff.mp hv) (hw i) hi
  refine ⟨v, _, hc, fun i j => ?_⟩
  change pair σ b (X ^ i *ᵥ v) (X ^ j *ᵥ v) = _
  rw [move_pow hx, Matrix.mulVec_mulVec, ← pow_add]
  split
  · rename_i h
    rw [h]
  · have hz : pair σ b v (X ^ (i+j) *ᵥ v) = 0 := by
      by_contra h
      have := hp (i+j) h
      have := hp n hc
      omega
    rw [hz,mul_zero]

end Langlands.Endoscopy.Generic
