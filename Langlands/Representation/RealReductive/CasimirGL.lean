import Langlands.Representation.RealReductive.SpinHighestWeight
import Langlands.Representation.Archimedean.GLTensorPRVStatement

/-!
# The Casimir element of `𝔤𝔩_n(ℂ)`

For a representation `ρ` of `𝔤𝔩_n(ℂ)` let `C = ∑_{p,q} ρ(E_pq) ρ(E_qp)`.
* `C` commutes with every `ρ(Z)`;
* on a highest weight vector of weight `μ`, `C` acts by
  `∑_p μ_p² + ∑_{p<q} (μ_p - μ_q) = ∑_p μ_p² + 2 ∑_p μ_p ρ_p`, `ρ_p = (n-1)/2 - p`;
* for a `ℂ`-linear map `L`, `∑_a L(x_a)² = C_L` for the Hermitian frame and
  `∑_i L(y_i)² = -C_L` for the skew-Hermitian frame.
-/

noncomputable section

namespace Langlands.RealReductive.DiracGL

open Matrix Langlands.RealReductive.Dirac Langlands.RealReductive.DiracSpin

set_option autoImplicit false

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ}

section Rep

variable {W : Type*} [AddCommGroup W] [Module ℂ W]
  (ρ : Matrix (Fin n) (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ W)

theorem sum_sum_ite_left {A : Type*} [AddCommMonoid A] (c : Fin n) (f : Fin n → Fin n → A) :
    ∑ x, ∑ y, (if c = x then f x y else 0) = ∑ y, f c y := by
  rw [Finset.sum_eq_single c]
  · simp
  · intro x _ hx; simp [Ne.symm hx]
  · intro h; exact absurd (Finset.mem_univ c) h

theorem sum_sum_ite_right {A : Type*} [AddCommMonoid A] (c : Fin n) (f : Fin n → Fin n → A) :
    ∑ x, ∑ y, (if x = c then f x y else 0) = ∑ y, f c y := by
  rw [Finset.sum_eq_single c]
  · simp
  · intro x _ hx; simp [hx]
  · intro h; exact absurd (Finset.mem_univ c) h

theorem lieHom_mul_eq (A B : Matrix (Fin n) (Fin n) ℂ) :
    ρ A * ρ B = ρ ⁅A, B⁆ + ρ B * ρ A := by
  rw [LieHom.map_lie, Ring.lie_def]; abel

/-- **The Casimir element on a highest weight vector.** -/
theorem casimir_hw {μ : Fin n → ℂ} {w : W}
    (hw : Langlands.Archimedean.GLPRV.IsHighestWeightVector ρ μ w) :
    ∑ p, ∑ q, ρ (single p q 1) (ρ (single q p 1) w) =
      (∑ p, μ p ^ 2 + ∑ p, ∑ q, if p < q then μ p - μ q else 0) • w := by
  have hterm : ∀ p q : Fin n, ρ (single p q 1) (ρ (single q p 1) w) =
      ((if p = q then μ p ^ 2 else 0) + if p < q then μ p - μ q else 0) • w := by
    intro p q
    rcases lt_trichotomy p q with h | h | h
    · have := congrArg (fun T : Module.End ℂ W => T w) (lieHom_mul_eq ρ (single p q 1) (single q p 1))
      simp only [Module.End.mul_apply, LinearMap.add_apply] at this
      rw [this, hw.2.1 p q h, map_zero, add_zero, lie_single_single, ite_eq_left rfl, ite_eq_left rfl,
        map_sub, LinearMap.sub_apply, hw.2.2, hw.2.2, ite_eq_right (ne_of_lt h), ite_eq_left h, zero_add,
        sub_smul]
    · subst h
      rw [hw.2.2, map_smul, hw.2.2, smul_smul, ite_eq_left rfl, ite_eq_right (lt_irrefl _), add_zero, sq]
    · rw [hw.2.1 q p h, map_zero, ite_eq_right (ne_of_lt h).symm, ite_eq_right (not_lt.mpr h.le), add_zero,
        zero_smul]
  simp only [hterm, ← Finset.sum_smul, Finset.sum_add_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

theorem casimir_commute_single (a b : Fin n) :
    ρ (single a b 1) * (∑ p, ∑ q, ρ (single p q 1) * ρ (single q p 1)) =
      (∑ p, ∑ q, ρ (single p q 1) * ρ (single q p 1)) * ρ (single a b 1) := by
  have hexp : ∀ p q : Fin n, ρ (single a b 1) * (ρ (single p q 1) * ρ (single q p 1)) =
      ρ ⁅single a b (1 : ℂ), single p q 1⁆ * ρ (single q p 1) +
        ρ (single p q 1) * ρ ⁅single a b (1 : ℂ), single q p 1⁆ +
        ρ (single p q 1) * ρ (single q p 1) * ρ (single a b 1) := by
    intro p q
    rw [← mul_assoc, lieHom_mul_eq ρ (single a b 1) (single p q 1), add_mul, mul_assoc,
      lieHom_mul_eq ρ (single a b 1) (single q p 1), mul_add, ← mul_assoc]
    abel
  rw [Finset.mul_sum]
  simp only [Finset.mul_sum, hexp, Finset.sum_add_distrib, Finset.sum_mul]
  have hzero : ∑ p, ∑ q, (ρ ⁅single a b (1 : ℂ), single p q 1⁆ * ρ (single q p 1) +
      ρ (single p q 1) * ρ ⁅single a b (1 : ℂ), single q p 1⁆) = 0 := by
    simp only [lie_single_single, map_sub, apply_ite ρ, map_zero, ite_mul, mul_ite, zero_mul,
      mul_zero, sub_mul, mul_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [sum_sum_ite_left, sum_sum_ite_right]
    abel
  have hzero' : ∑ p, ∑ q, ρ ⁅single a b (1 : ℂ), single p q 1⁆ * ρ (single q p 1) +
      ∑ p, ∑ q, ρ (single p q 1) * ρ ⁅single a b (1 : ℂ), single q p 1⁆ = 0 := by
    rw [← hzero]
    simp only [Finset.sum_add_distrib]
  rw [hzero', zero_add]

theorem rho_expand (Z : Matrix (Fin n) (Fin n) ℂ) :
    ρ Z = ∑ a, ∑ b, Z a b • ρ (single a b 1) := by
  have h := matrix_eq_sum_single Z
  calc ρ Z = ρ (∑ a, ∑ b, single a b (Z a b)) := congrArg ρ h
    _ = ∑ a, ∑ b, Z a b • ρ (single a b 1) := by
      simp only [map_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [single_eq_smul, map_smul]

/-- **The Casimir element is central.** -/
theorem casimir_commute (Z : Matrix (Fin n) (Fin n) ℂ) :
    ρ Z * (∑ p, ∑ q, ρ (single p q 1) * ρ (single q p 1)) =
      (∑ p, ∑ q, ρ (single p q 1) * ρ (single q p 1)) * ρ Z := by
  have hF : ∀ C : Module.End ℂ W, ρ Z * C - C * ρ Z =
      ∑ a, ∑ b, Z a b • (ρ (single a b 1) * C - C * ρ (single a b 1)) := by
    intro C
    rw [rho_expand ρ Z, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub]
  have hz : ∑ a, ∑ b, Z a b • (ρ (single a b 1) * (∑ p, ∑ q, ρ (single p q 1) * ρ (single q p 1)) -
      (∑ p, ∑ q, ρ (single p q 1) * ρ (single q p 1)) * ρ (single a b 1)) = 0 :=
    Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by
      rw [casimir_commute_single, sub_self, smul_zero]
  exact sub_eq_zero.mp ((hF _).trans hz)

end Rep

/-! ## Frame sums -/

theorem sum_kFin_pairs {A : Type*} [AddCommMonoid A] (f : Matrix (Fin n) (Fin n) ℂ → A) :
    ∑ a : Fin (n * n), f (kFrameFin a) = ∑ ab, f (kFrame ab) := by
  rw [← Equiv.sum_comp finProdFinEquiv]
  simp [kFrameFin]

/-- `∑_i y_i ⊗ y_i = -∑_{p,q} E_pq ⊗ E_qp` for the skew-Hermitian frame. -/
theorem sum_kframe_bilin {A : Type*} [AddCommGroup A] [Module ℂ A]
    (Φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] A) :
    ∑ a, Φ (kFrameFin a) (kFrameFin a) = -∑ p, ∑ q, Φ (single p q 1) (single q p 1) := by
  have hexp : ∀ X Y : Matrix (Fin n) (Fin n) ℂ, Φ X Y = ∑ i, ∑ j, X i j • Φ (single i j 1) Y := by
    intro X Y
    conv_lhs => rw [matrix_eq_sum_single X]
    simp only [map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [single_eq_smul, map_smul, LinearMap.smul_apply]
  simp only [hexp (kFrameFin _)]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [← map_smul, ← map_sum, ← map_neg]
  congr 1
  have h := complex_expansion_k (single j i (1 : ℂ))
  rw [← sum_kFin_pairs (fun X => trace (single j i (1 : ℂ) * X) • X)] at h
  simp only [trace_single_mul'] at h
  exact h

/-- The bilinear map `(U, V) ↦ L(U) L(V)`. -/
def mulBilin {W : Type*} [AddCommGroup W] [Module ℂ W]
    (L : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Module.End ℂ W) :
    Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Module.End ℂ W :=
  LinearMap.mk₂ ℂ (fun U V => L U * L V)
    (fun U U' V => by rw [map_add, add_mul])
    (fun c U V => by rw [map_smul, smul_mul_assoc])
    (fun U V V' => by rw [map_add, mul_add])
    (fun c U V => by rw [map_smul, mul_smul_comm])

theorem sum_pFrameFin_sq {W : Type*} [AddCommGroup W] [Module ℂ W]
    (L : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Module.End ℂ W) :
    ∑ a, L (pFrameFin a) * L (pFrameFin a) = ∑ p, ∑ q, L (single p q 1) * L (single q p 1) :=
  sum_frame_bilin (mulBilin L)

theorem sum_kFrameFin_sq {W : Type*} [AddCommGroup W] [Module ℂ W]
    (L : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Module.End ℂ W) :
    ∑ a, L (kFrameFin a) * L (kFrameFin a) = -∑ p, ∑ q, L (single p q 1) * L (single q p 1) :=
  sum_kframe_bilin (mulBilin L)

/-- `∑_{p<q} (μ_p - μ_q) = 2 ∑_p μ_p ρ_p`. -/
theorem sum_lt_sub (μ : Fin n → ℂ) :
    ∑ p, ∑ q, (if p < q then μ p - μ q else 0) =
      2 * ∑ p, μ p * (((n : ℂ) - 1) / 2 - ((p : ℕ) : ℂ)) := by
  have h1 : ∑ p, ∑ q, (if p < q then μ p - μ q else 0) =
      ∑ p, ∑ q, (if p < q then μ p else 0) - ∑ p, ∑ q, (if p < q then μ q else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs <;> simp
  have h2 : ∑ p, ∑ q, (if p < q then μ q else 0) = ∑ q, ∑ p, (if p < q then μ q else 0) :=
    Finset.sum_comm
  rw [h1, h2]
  simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    Finset.filter_lt_eq_Ioi, Finset.filter_gt_eq_Iio, nsmul_eq_mul, card_Ioi_cast, card_Iio_cast]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

end Langlands.RealReductive.DiracGL
