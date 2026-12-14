import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateAverage

/-! # Averaging in inverse Gram coordinates -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Shimura.PEL.KottwitzPointCount

theorem virtualAverage {A : Type} [Ring A] [Nontrivial A] [Algebra ℚ A]
    [FiniteDimensional ℚ A] (σ : AlgebraInvolution ℚ A) (τ : A →ₗ[ℚ] ℚ) :
    VirtualAverageStatement σ τ := by
  intro hτ
  let B : LinearMap.BilinForm ℚ A := LinearMap.mk₂ ℚ (fun x y => τ (x * σ y) + τ (y * σ x))
    (by intros; simp only [add_mul, σ.apply_add, mul_add, map_add]; abel)
    (by intros; simp only [smul_mul_assoc, σ.apply_smul, mul_smul_comm, map_smul, smul_add])
    (by intros; simp only [add_mul, σ.apply_add, mul_add, map_add]; abel)
    (by intros; simp only [smul_mul_assoc, σ.apply_smul, mul_smul_comm, map_smul, smul_add])
  have hB : B.IsSymm := ⟨fun _ _ => add_comm _ _⟩
  have ha (x y a : A) : B (x * a) y = B (y * σ a) x := by
    simp only [B, LinearMap.mk₂_apply, σ.apply_mul, σ.apply_apply, mul_assoc, add_comm]
  let : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero
  obtain ⟨b,hb⟩ := LinearMap.BilinForm.exists_orthogonal_basis hB
  let c := fun i => (B (b i) (b i))⁻¹
  have hp (i) : 0 < B (b i) (b i) := add_pos (hτ _ (b.ne_zero i)) (hτ _ (b.ne_zero i))
  have hc (x : A) (i) : b.repr x i = B x (b i) * c i := by
    have H : B x (b i) = b.repr x i * B (b i) (b i) := by
      conv_lhs => rw [← b.sum_repr x]
      rw [map_sum, LinearMap.sum_apply, Finset.sum_eq_single i]
      · rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
      · intro j _ hji
        rw [map_smul, LinearMap.smul_apply, show B (b j) (b i) = 0 from hb hji, smul_zero]
      · simp
    rw [H, mul_assoc, show B (b i) (b i) * c i = 1 from mul_inv_cancel₀ (hp i).ne', mul_one]
  refine ⟨b,c,fun i => inv_pos.mpr (hp i), ?_⟩
  intro V _ _ T a
  have hl (i) : T (b i * a) (b i) = ∑ j, b.repr (b i * a) j • T (b j) (b i) := by
    conv_lhs => rw [← b.sum_repr (b i * a)]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
  have hr (i) : T (b i) (b i * σ a) = ∑ j, b.repr (b i * σ a) j • T (b i) (b j) := by
    conv_lhs => rw [← b.sum_repr (b i * σ a)]
    simp only [map_sum, map_smul]
  simp only [hl, hr, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hc, hc, ha (b j) (b i) a]
  simp only [mul_left_comm, mul_comm, mul_assoc]

end Langlands.Shimura.PEL.KottwitzPointCount
