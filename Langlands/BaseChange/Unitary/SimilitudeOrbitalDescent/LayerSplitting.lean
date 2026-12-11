import Langlands.BaseChange.Unitary.SimilitudeOrbitalDescent.Supports

/-! # Splitting the layers of the strictly upper blocks

For a similitude model over a field `F` of characteristic zero, the `F`-subspace of
matrices supported on the blocks at a fixed distance above the diagonal is the direct sum of
its skew-adjoint part and the image of that part under multiplication by a central unit `ε`
with `ε* = -ε`. Consequently the determinant over `F` of an endomorphism commuting with `ε`
on such a layer is the square of its determinant on the skew-adjoint part, and the
determinant on all strictly upper blocks is the product over the layers. -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary

open GeneralLinear (BlockShape)

universe u v r

namespace SimilitudeModel

variable {F : Type r} [Field F] [TopologicalSpace F] {n : ℕ}
  (C : SimilitudeModel.{u, v} F n)

/-- Scalar matrices with entries in the coefficient algebra. -/
def coeffMatrix : C.M →+* C.unitary.R :=
  C.unitary.matrixCoordinates.toRingHom.comp (Matrix.scalar (Fin n))

theorem coeffMatrix_component (m : C.M) (w : C.unitary.W) :
    C.coeffMatrix m w = Matrix.diagonal fun _ : Fin n => m w := by
  ext i j
  change Matrix.diagonal (fun _ => m) i j w = _
  by_cases h : i = j <;> simp [h]

theorem coeffMatrix_mul_entry (m : C.M) (Y : C.unitary.R) (w : C.unitary.W) (i j : Fin n) :
    (C.coeffMatrix m * Y) w i j = m w * Y w i j := by
  change (C.coeffMatrix m w * Y w) i j = _
  rw [C.coeffMatrix_component, Matrix.diagonal_mul]

theorem mul_coeffMatrix_entry (m : C.M) (Y : C.unitary.R) (w : C.unitary.W) (i j : Fin n) :
    (Y * C.coeffMatrix m) w i j = Y w i j * m w := by
  change (Y w * C.coeffMatrix m w) i j = _
  rw [C.coeffMatrix_component, Matrix.mul_diagonal]

theorem coeffMatrix_commute (m : C.M) (Y : C.unitary.R) :
    C.coeffMatrix m * Y = Y * C.coeffMatrix m := by
  funext w i j
  rw [coeffMatrix_mul_entry, mul_coeffMatrix_entry, mul_comm]

theorem adjoint_coeffMatrix (m : C.M) :
    C.adjoint (C.coeffMatrix m) = C.coeffMatrix (C.unitary.coefficientConjugation m) := by
  funext w i j
  rw [C.adjoint_entry, C.coeffMatrix_component, C.coeffMatrix_component, Matrix.diagonal_apply,
    Matrix.diagonal_apply]
  by_cases h : i = j
  · subst h
    rw [ite_eq_left rfl, ite_eq_left rfl]
    rfl
  · rw [ite_eq_right fun h' => h (Fin.rev_injective h').symm, ite_eq_right h, map_zero]

theorem coeffMatrix_mul_mem_supportSubmodule (m : C.M)
    {S : C.unitary.W → Fin n → Fin n → Prop} {Y : C.unitary.R}
    (hY : Y ∈ C.supportSubmodule S) : C.coeffMatrix m * Y ∈ C.supportSubmodule S := by
  intro w i j h
  rw [coeffMatrix_mul_entry, hY w i j h, mul_zero]

/-- A non-fixed coefficient gives a unit `e` with `ē = -e`: take `e = a - ā`, whose square
is a nonzero scalar. -/
theorem exists_skew_unit (he : ∃ a : C.M, C.unitary.coefficientConjugation a ≠ a) :
    ∃ e : C.Mˣ, C.unitary.coefficientConjugation (e : C.M) = -e := by
  obtain ⟨a, ha⟩ := he
  have hσσ (x : C.M) :
      C.unitary.coefficientConjugation (C.unitary.coefficientConjugation x) = x :=
    funext (C.unitary.c_involutive x)
  let e : C.M := a - C.unitary.coefficientConjugation a
  have hσe : C.unitary.coefficientConjugation e = -e := by
    simp only [e, map_sub, hσσ, neg_sub]
  have hfix : C.unitary.coefficientConjugation (e * e) = e * e := by
    rw [map_mul, hσe, neg_mul_neg]
  obtain ⟨t, ht⟩ := (C.fixedCoefficients (e * e)).mp hfix
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [map_zero] at ht
    apply ha
    have he0 : e = 0 := by
      funext w
      exact mul_self_eq_zero.mp (congrFun ht w).symm
    exact (sub_eq_zero.mp he0).symm
  have hunit : e * (e * C.scalar t⁻¹) = 1 := by
    rw [← mul_assoc, ← ht, ← map_mul, mul_inv_cancel₀ ht0, map_one]
  exact ⟨⟨e, e * C.scalar t⁻¹, hunit, by rw [mul_comm]; exact hunit⟩, hσe⟩

variable (P : StandardLeviShape C.unitary)

theorem upperBlocks_eq_bot_of_le {k : ℕ} (hk : n ≤ k) : C.upperBlocks P k = ⊥ := by
  refine C.blockSupport_eq_bot P fun w a b h => ?_
  have hb := b.isLt
  have hl := C.length_blocks_le P w
  omega

section Skew

variable [CharZero F] (e : C.Mˣ) (he : C.unitary.coefficientConjugation (e : C.M) = -e)

include he in
/-- A layer is the sum of its skew-adjoint part and `e` times its skew-adjoint part. -/
theorem layerBlocks_eq_skewLayer_sup (k : ℕ) :
    C.layerBlocks P k =
      C.skewLayer P k ⊔ (C.skewLayer P k).map (LinearMap.mulLeft F (C.coeffMatrix e)) := by
  apply le_antisymm
  · intro Y hY
    have hσinv : C.unitary.coefficientConjugation (↑e⁻¹ : C.M) = -↑e⁻¹ := by
      have h1 : C.unitary.coefficientConjugation (↑e⁻¹ : C.M) *
          C.unitary.coefficientConjugation (e : C.M) = 1 := by
        rw [← map_mul, Units.inv_mul, map_one]
      rw [he] at h1
      calc C.unitary.coefficientConjugation (↑e⁻¹ : C.M)
          = C.unitary.coefficientConjugation (↑e⁻¹ : C.M) * (-↑e * -↑e⁻¹) := by
            rw [neg_mul_neg, Units.mul_inv, mul_one]
        _ = -↑e⁻¹ := by rw [← mul_assoc, h1, one_mul]
    have hYadj : C.adjoint Y ∈ C.layerBlocks P k := C.adjoint_mem_layerBlocks P hY
    let A : C.unitary.R := (2 : F)⁻¹ • (Y - C.adjoint Y)
    let H : C.unitary.R := (2 : F)⁻¹ • (Y + C.adjoint Y)
    let Z : C.unitary.R := C.coeffMatrix ↑e⁻¹ * H
    have hA : A ∈ C.skewLayer P k := by
      refine ⟨Submodule.smul_mem _ _ (sub_mem hY hYadj), C.mem_skewSubmodule.mpr ?_⟩
      change C.adjoint.linear ((2 : F)⁻¹ • (Y - C.adjoint.linear Y)) = _
      rw [map_smul, map_sub]
      change (2 : F)⁻¹ • (C.adjoint Y - C.adjoint (C.adjoint Y)) = _
      rw [C.adjoint.apply_apply, ← smul_neg, neg_sub]
    have hH : H ∈ C.layerBlocks P k := Submodule.smul_mem _ _ (add_mem hY hYadj)
    have hHadj : C.adjoint H = H := by
      change C.adjoint.linear ((2 : F)⁻¹ • (Y + C.adjoint.linear Y)) = _
      rw [map_smul, map_add]
      change (2 : F)⁻¹ • (C.adjoint Y + C.adjoint (C.adjoint Y)) = _
      rw [C.adjoint.apply_apply, add_comm]
    have hZ : Z ∈ C.skewLayer P k := by
      refine ⟨C.coeffMatrix_mul_mem_supportSubmodule _ hH, C.mem_skewSubmodule.mpr ?_⟩
      change C.adjoint (C.coeffMatrix ↑e⁻¹ * H) = -(C.coeffMatrix ↑e⁻¹ * H)
      rw [C.adjoint.apply_mul, hHadj, C.adjoint_coeffMatrix, hσinv, map_neg, mul_neg,
        ← C.coeffMatrix_commute]
    have hεZ : C.coeffMatrix e * Z = H := by
      change C.coeffMatrix e * (C.coeffMatrix ↑e⁻¹ * H) = H
      rw [← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]
    have hsum : Y = A + C.coeffMatrix e * Z := by
      rw [hεZ]
      change Y = (2 : F)⁻¹ • (Y - C.adjoint Y) + (2 : F)⁻¹ • (Y + C.adjoint Y)
      rw [← smul_add, sub_add_add_cancel, ← two_smul F Y, smul_smul,
        inv_mul_cancel₀ two_ne_zero, one_smul]
    rw [hsum]
    exact Submodule.add_mem_sup hA ⟨Z, hZ, rfl⟩
  · refine sup_le inf_le_left ?_
    rintro _ ⟨Z, hZ, rfl⟩
    exact C.coeffMatrix_mul_mem_supportSubmodule _ hZ.1

include he in
theorem disjoint_skewLayer_map (k : ℕ) :
    Disjoint (C.skewLayer P k)
      ((C.skewLayer P k).map (LinearMap.mulLeft F (C.coeffMatrix e))) := by
  rw [Submodule.disjoint_def]
  rintro _ hY ⟨Z, hZ, rfl⟩
  change C.coeffMatrix e * Z ∈ C.skewLayer P k at hY
  change C.coeffMatrix e * Z = 0
  have h1 : C.adjoint (C.coeffMatrix e * Z) = -(C.coeffMatrix e * Z) :=
    C.mem_skewSubmodule.mp hY.2
  have h2 : C.adjoint (C.coeffMatrix e * Z) = C.coeffMatrix e * Z := by
    rw [C.adjoint.apply_mul, C.mem_skewSubmodule.mp hZ.2, C.adjoint_coeffMatrix, he, map_neg,
      neg_mul_neg, C.coeffMatrix_commute]
  have h3 : (2 : F) • (C.coeffMatrix e * Z) = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h2]
    rw [h1, neg_add_cancel]
  exact (smul_eq_zero.mp h3).resolve_left two_ne_zero

include he in
/-- The determinant of an endomorphism commuting with `e` on a layer is the square of its
determinant on the skew-adjoint part of the layer. -/
theorem det_restrict_layerBlocks [FiniteDimensional F C.unitary.R] (k : ℕ)
    (f : C.unitary.R →ₗ[F] C.unitary.R)
    (hcomm : ∀ Y, f (C.coeffMatrix e * Y) = C.coeffMatrix e * f Y)
    (hskew : ∀ Y ∈ C.skewLayer P k, f Y ∈ C.skewLayer P k)
    (hlayer : ∀ Y ∈ C.layerBlocks P k, f Y ∈ C.layerBlocks P k) :
    LinearMap.det (f.restrict hlayer) = LinearMap.det (f.restrict hskew) ^ 2 := by
  have hsplit := C.layerBlocks_eq_skewLayer_sup P e he k
  have h' : ∀ Y ∈ C.skewLayer P k ⊔ (C.skewLayer P k).map (LinearMap.mulLeft F (C.coeffMatrix e)),
      f Y ∈ C.skewLayer P k ⊔ (C.skewLayer P k).map (LinearMap.mulLeft F (C.coeffMatrix e)) := by
    rw [← hsplit]
    exact hlayer
  rw [det_restrict_congr f hsplit hlayer h']
  refine det_restrict_sup_map f (LinearMap.mulLeft F (C.coeffMatrix e)) ?_ hcomm hskew
    (C.disjoint_skewLayer_map P e he k) h'
  intro Y Y' h
  exact (e.isUnit.map C.coeffMatrix).mul_left_cancel h

end Skew

/-- The determinant on the blocks at distance at least `k + 1` is the product of the
determinants on the layers at distances `k + 1, …, n`. -/
theorem det_restrict_upperBlocks [FiniteDimensional F C.unitary.R]
    (f : C.unitary.R →ₗ[F] C.unitary.R)
    (hupper : ∀ k, ∀ Y ∈ C.upperBlocks P k, f Y ∈ C.upperBlocks P k)
    (hlayer : ∀ k, ∀ Y ∈ C.layerBlocks P k, f Y ∈ C.layerBlocks P k) (k : ℕ) :
    LinearMap.det (f.restrict (hupper k)) =
      ∏ j ∈ Finset.Ico k n, LinearMap.det (f.restrict (hlayer j)) := by
  obtain ⟨m, hm⟩ : ∃ m, m = n - k := ⟨_, rfl⟩
  induction m generalizing k with
  | zero =>
    rw [Finset.Ico_eq_empty (by omega), Finset.prod_empty]
    have hbot := C.upperBlocks_eq_bot_of_le P (k := k) (by omega)
    have : Subsingleton (C.upperBlocks P k) := by
      rw [hbot]
      infer_instance
    exact LinearMap.det_eq_one_of_subsingleton _
  | succ m ih =>
    have hk : k < n := by omega
    rw [Finset.prod_eq_prod_Ico_succ_bot hk, ← ih (k + 1) (by omega)]
    have hsplit := C.upperBlocks_eq_layer_sup P k
    have h' : ∀ Y ∈ C.layerBlocks P k ⊔ C.upperBlocks P (k + 1),
        f Y ∈ C.layerBlocks P k ⊔ C.upperBlocks P (k + 1) := by
      rw [← hsplit]
      exact hupper k
    rw [det_restrict_congr f hsplit (hupper k) h',
      det_restrict_sup f (C.disjoint_layerBlocks_upperBlocks P k) (hlayer k) (hupper (k + 1)) h']

end SimilitudeModel

end Langlands.BaseChange.Unitary
