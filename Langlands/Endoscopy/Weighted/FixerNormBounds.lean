import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.TensorProduct.Basic

/-! # Weighted coordinate bounds preserved by scalar extensions of linear maps -/

noncomputable section

open scoped TensorProduct

namespace Langlands.Endoscopy.Weighted.FixerNormBounds

variable {F K : Type*} [NontriviallyNormedField F] [NontriviallyNormedField K] [NormedAlgebra F K]
  {V W J : Type*} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module K W] [Fintype J]

/-- A linear map out of a finite product is bounded by the supremum of the
inputs times the sum of the norms of its values on the coordinate vectors. -/
theorem norm_apply_le {ι : Type*} [Fintype ι] [DecidableEq J] (L : (J → K) →ₗ[K] (ι → K))
    (y : J → K) {s : ℝ} (hy : ∀ j, ‖y j‖ ≤ s) (k : ι) :
    ‖L y k‖ ≤ (∑ j, ‖L (Pi.single j 1) k‖) * s := by
  have hL : L y = ∑ j, y j • L (Pi.single j 1) := by
    conv_lhs => rw [← Finset.univ_sum_single y]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← map_smul, ← Pi.single_smul', smul_eq_mul, mul_one]
  rw [hL, Finset.sum_apply, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (hy j) (norm_nonneg _)

/-- There is a positive number below every value of a positive function on a
finite type. -/
theorem exists_pos_le (ρ : J → ℝ) (hρ : ∀ j, 0 < ρ j) : ∃ δ > 0, ∀ j, δ ≤ ρ j := by
  have hs : 0 ≤ ∑ j, (ρ j)⁻¹ := Finset.sum_nonneg fun j _ => (inv_pos.mpr (hρ j)).le
  refine ⟨(∑ j, (ρ j)⁻¹ + 1)⁻¹, inv_pos.mpr (by linarith), fun j => ?_⟩
  rw [inv_le_comm₀ (by linarith) (hρ j)]
  have := Finset.single_le_sum (f := fun j => (ρ j)⁻¹)
    (fun j _ => (inv_pos.mpr (hρ j)).le) (Finset.mem_univ j)
  linarith

/-- If a linear map moves each vector of a basis by a sufficiently small
amount in the coordinates `Φ`, its scalar extension moves every vector `Y`
with weighted bound `‖Φ Y j‖ ≤ t ρ j` by at most `η t ρ j` in each
coordinate, for all `t ≥ 0` at once. -/
theorem exists_diff [DecidableEq J] {n : ℕ} (u : Module.Basis (Fin n) F V)
    (κ : K ⊗[F] V ≃ₗ[K] W) (Φ : W →ₗ[K] (J → K)) (hΦ : Function.Injective Φ)
    (ρ : J → ℝ) (hρ : ∀ j, 0 < ρ j) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ A : V →ₗ[F] V,
      (∀ k j, ‖Φ (κ (1 ⊗ₜ (A (u k) - u k))) j‖ ≤ ε) →
      ∀ t, 0 ≤ t → ∀ Y : W, (∀ j, ‖Φ Y j‖ ≤ t * ρ j) →
        ∀ j, ‖Φ (κ (A.baseChange K (κ.symm Y))) j - Φ Y j‖ ≤ η * (t * ρ j) := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective Φ (LinearMap.ker_eq_bot.mpr hΦ)
  let cf : (J → K) →ₗ[K] (Fin n → K) :=
    (u.baseChange K).equivFun.toLinearMap ∘ₗ κ.symm.toLinearMap ∘ₗ g
  have hcf : ∀ Y, cf (Φ Y) = (u.baseChange K).equivFun (κ.symm Y) := by
    intro Y
    change (u.baseChange K).equivFun (κ.symm (g (Φ Y))) = _
    rw [← LinearMap.comp_apply g Φ, hg, LinearMap.id_apply]
  obtain ⟨δ₀, hδ₀, hδρ⟩ := exists_pos_le ρ hρ
  set δ : ℝ := η * δ₀ with hδdef
  have hδ : 0 < δ := mul_pos hη hδ₀
  set Lc : ℝ := ∑ k, ∑ j, ‖cf (Pi.single j 1) k‖ with hLc
  set ρs : ℝ := ∑ j, ρ j with hρs
  have hLc0 : 0 ≤ Lc := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hρs0 : 0 ≤ ρs := Finset.sum_nonneg fun j _ => (hρ j).le
  have hρle : ∀ j, ρ j ≤ ρs := fun j =>
    Finset.single_le_sum (f := ρ) (fun j _ => (hρ j).le) (Finset.mem_univ j)
  have hpos : 0 < ((n : ℝ) + 1) * (Lc + 1) * (ρs + 1) := by positivity
  refine ⟨δ / (((n : ℝ) + 1) * (Lc + 1) * (ρs + 1)), div_pos hδ hpos, ?_⟩
  intro A hA t ht Y hY j
  set ε := δ / (((n : ℝ) + 1) * (Lc + 1) * (ρs + 1)) with hε
  set c := (u.baseChange K).equivFun (κ.symm Y) with hc
  -- the coefficients of `Y` are bounded by `Lc * t * ρs`
  have hcb : ∀ k, ‖c k‖ ≤ Lc * (t * ρs) := by
    intro k
    rw [hc, ← hcf]
    refine (norm_apply_le cf (Φ Y) (fun j => (hY j).trans
      (mul_le_mul_of_nonneg_left (hρle j) ht)) k).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg ht hρs0)
    exact Finset.single_le_sum (f := fun k => ∑ j, ‖cf (Pi.single j 1) k‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ k)
  have hz : κ.symm Y = ∑ k, c k • ((1 : K) ⊗ₜ[F] u k) := by
    conv_lhs => rw [← (u.baseChange K).sum_equivFun (κ.symm Y)]
    simp only [Module.Basis.baseChange_apply, hc]
  have hdiff : A.baseChange K (κ.symm Y) - κ.symm Y =
      ∑ k, c k • ((1 : K) ⊗ₜ[F] (A (u k) - u k)) := by
    rw [hz, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, LinearMap.baseChange_tmul, TensorProduct.tmul_sub, smul_sub]
  have hsplit : Φ (κ (A.baseChange K (κ.symm Y))) j =
      Φ Y j + ∑ k, c k * Φ (κ ((1 : K) ⊗ₜ[F] (A (u k) - u k))) j := by
    have h1 : A.baseChange K (κ.symm Y) =
        κ.symm Y + ∑ k, c k • ((1 : K) ⊗ₜ[F] (A (u k) - u k)) := by
      rw [← hdiff, add_sub_cancel]
    rw [h1, map_add, map_add, LinearEquiv.apply_symm_apply, Pi.add_apply, map_sum, map_sum,
      Finset.sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, map_smul, Pi.smul_apply, smul_eq_mul]
  have hsmall : ‖∑ k, c k * Φ (κ ((1 : K) ⊗ₜ[F] (A (u k) - u k))) j‖ ≤ η * (t * ρ j) := by
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ k, ‖c k * Φ (κ ((1 : K) ⊗ₜ[F] (A (u k) - u k))) j‖ ≤
        Lc * (t * ρs) * ε := by
      intro k
      rw [norm_mul]
      exact mul_le_mul (hcb k) (hA k j) (norm_nonneg _)
        (mul_nonneg hLc0 (mul_nonneg ht hρs0))
    refine (Finset.sum_le_sum fun k _ => hterm k).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    -- `n * (Lc * (t * ρs)) * ε ≤ t * δ ≤ η * (t * ρ j)`
    have hkey : (n : ℝ) * (Lc * ρs) * ε ≤ δ := by
      rw [hε, mul_div_assoc', div_le_iff₀ hpos]
      have h1 : (n : ℝ) * (Lc * ρs) ≤ ((n : ℝ) + 1) * (Lc + 1) * (ρs + 1) := by
        have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        nlinarith [mul_nonneg hn hLc0, mul_nonneg hLc0 hρs0, mul_nonneg hn (mul_nonneg hLc0 hρs0)]
      calc (n : ℝ) * (Lc * ρs) * δ ≤ (((n : ℝ) + 1) * (Lc + 1) * (ρs + 1)) * δ :=
            mul_le_mul_of_nonneg_right h1 hδ.le
        _ = δ * (((n : ℝ) + 1) * (Lc + 1) * (ρs + 1)) := mul_comm _ _
    calc (n : ℝ) * (Lc * (t * ρs) * ε) = t * ((n : ℝ) * (Lc * ρs) * ε) := by ring
      _ ≤ t * δ := mul_le_mul_of_nonneg_left hkey ht
      _ = η * (t * δ₀) := by rw [hδdef]; ring
      _ ≤ η * (t * ρ j) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hδρ j) ht) hη.le
  rw [hsplit, add_sub_cancel_left]
  exact hsmall

/-- Extension of scalars `x ↦ 1 ⊗ x` is injective over a field. -/
theorem one_tmul_injective {n : ℕ} (u : Module.Basis (Fin n) F V) :
    Function.Injective (fun x : V => (1 : K) ⊗ₜ[F] x) := by
  intro x y h
  apply u.equivFun.injective
  funext i
  have h1 := congrArg (fun z => (u.baseChange K).repr z i) h
  simp only [Module.Basis.baseChange_repr_tmul] at h1
  rw [Algebra.smul_def, Algebra.smul_def, mul_one, mul_one] at h1
  simpa only [Module.Basis.equivFun_apply] using (algebraMap F K).injective h1

/-- If the scalar extension of `A` preserves the weighted bounds
`‖Φ Y j‖ ≤ τ d * ρ j` for a family of scales `τ d` that is unbounded above,
the coordinates of the images under `A` of the basis vectors are bounded
independently of `A`. -/
theorem exists_bound [CompleteSpace F] [DecidableEq J] {n : ℕ} (u : Module.Basis (Fin n) F V)
    (κ : K ⊗[F] V ≃ₗ[K] W) (Φ : W →ₗ[K] (J → K)) (hΦ : Function.Injective Φ)
    (ρ : J → ℝ) (hρ : ∀ j, 0 < ρ j) {T : Type*} (τ : T → ℝ) (hτ : ∀ r, ∃ d, r ≤ τ d) :
    ∃ R : ℝ, ∀ A : V →ₗ[F] V,
      (∀ d (Y : W), (∀ j, ‖Φ Y j‖ ≤ τ d * ρ j) →
        ∀ j, ‖Φ (κ (A.baseChange K (κ.symm Y))) j‖ ≤ τ d * ρ j) →
      ∀ k l, ‖u.equivFun (A (u k)) l‖ ≤ R := by
  let Θ : K ⊗[F] V →ₗ[K] (J → K) := Φ ∘ₗ κ.toLinearMap
  let π : V →ₗ[F] (J → K) := (Θ.restrictScalars F) ∘ₗ (TensorProduct.mk F K V 1)
  have hπ : ∀ x, π x = Φ (κ ((1 : K) ⊗ₜ[F] x)) := fun x => rfl
  let f : (Fin n → F) →ₗ[F] (J → K) := π ∘ₗ u.equivFun.symm.toLinearMap
  have hf : LinearMap.ker f = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro x y h
    have h1 : (1 : K) ⊗ₜ[F] u.equivFun.symm x = (1 : K) ⊗ₜ[F] u.equivFun.symm y :=
      κ.injective (hΦ h)
    exact u.equivFun.symm.injective (one_tmul_injective u h1)
  obtain ⟨C, -, hC⟩ := f.exists_antilipschitzWith hf
  have hCx : ∀ x, ‖x‖ ≤ (C : ℝ) * ‖f x‖ := by
    intro x
    have := hC.le_mul_dist x 0
    rwa [map_zero, dist_zero_right, dist_zero_right] at this
  let t0 : Fin n → ℝ := fun k => ∑ j, ‖Φ (κ ((1 : K) ⊗ₜ[F] u k)) j‖ / ρ j
  have ht00 : ∀ k, 0 ≤ t0 k := fun k =>
    Finset.sum_nonneg fun j _ => div_nonneg (norm_nonneg _) (hρ j).le
  let dk : Fin n → T := fun k => (hτ (t0 k)).choose
  let tk : Fin n → ℝ := fun k => τ (dk k)
  have htk_ge : ∀ k, t0 k ≤ tk k := fun k => (hτ (t0 k)).choose_spec
  have htk0 : ∀ k, 0 ≤ tk k := fun k => (ht00 k).trans (htk_ge k)
  set ρs : ℝ := ∑ j, ρ j with hρs
  have hρs0 : 0 ≤ ρs := Finset.sum_nonneg fun j _ => (hρ j).le
  have hρle : ∀ j, ρ j ≤ ρs := fun j =>
    Finset.single_le_sum (f := ρ) (fun j _ => (hρ j).le) (Finset.mem_univ j)
  refine ⟨(C : ℝ) * ((∑ k, tk k) * ρs), fun A hA k l => ?_⟩
  have hY : ∀ j, ‖Φ (κ ((1 : K) ⊗ₜ[F] u k)) j‖ ≤ tk k * ρ j := by
    intro j
    have h1 : ‖Φ (κ ((1 : K) ⊗ₜ[F] u k)) j‖ / ρ j ≤ tk k :=
      (Finset.single_le_sum (f := fun j => ‖Φ (κ ((1 : K) ⊗ₜ[F] u k)) j‖ / ρ j)
        (fun j _ => div_nonneg (norm_nonneg _) (hρ j).le) (Finset.mem_univ j)).trans
        (htk_ge k)
    rwa [div_le_iff₀ (hρ j)] at h1
  have hAk := hA (dk k) _ hY
  rw [LinearEquiv.symm_apply_apply, LinearMap.baseChange_tmul] at hAk
  have hπA : ‖π (A (u k))‖ ≤ tk k * ρs := by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg (htk0 k) hρs0)).mpr fun j => ?_
    rw [hπ]
    exact (hAk j).trans (mul_le_mul_of_nonneg_left (hρle j) (htk0 k))
  have hfA : f (u.equivFun (A (u k))) = π (A (u k)) := by
    change π (u.equivFun.symm (u.equivFun (A (u k)))) = _
    rw [LinearEquiv.symm_apply_apply]
  have htk : tk k ≤ ∑ k, tk k :=
    Finset.single_le_sum (f := tk) (fun k _ => htk0 k) (Finset.mem_univ k)
  calc ‖u.equivFun (A (u k)) l‖ ≤ ‖u.equivFun (A (u k))‖ := norm_le_pi_norm _ l
    _ ≤ (C : ℝ) * ‖f (u.equivFun (A (u k)))‖ := hCx _
    _ ≤ (C : ℝ) * ((∑ k, tk k) * ρs) := by
      rw [hfA]
      exact mul_le_mul_of_nonneg_left (hπA.trans
        (mul_le_mul_of_nonneg_right htk hρs0)) C.coe_nonneg

end Langlands.Endoscopy.Weighted.FixerNormBounds
