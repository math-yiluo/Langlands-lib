import Langlands.BaseChange.Unitary.SimilitudeTwistedDescent.RingSupports
import Langlands.BaseChange.Unitary.SimilitudeOrbitalDescent.DeterminantSplitting

/-! # Splitting the layers of the strictly upper blocks over a commutative ring

For a similitude model over a commutative multiplier ring `S` in which `2` is invertible, the
`S`-submodule of matrices supported on the blocks at a fixed distance above the diagonal is the
direct sum of its skew-adjoint part and the image of that part under multiplication by a
central unit `ε` with `ε* = -ε`. Consequently, for a field `k` acting on the matrix algebra
through `S`, the `k`-determinant of an endomorphism commuting with `ε` on such a layer is the
square of its `k`-determinant on the skew-adjoint part, and the `k`-determinant on all strictly
upper blocks is the product over the layers. -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary

universe u v r

namespace SimilitudeModel

variable {S : Type r} [CommRing S] [TopologicalSpace S] {n : ℕ}
  (C : SimilitudeModel.{u, v} S n)

/-- Scalar matrices with entries in the coefficient algebra. -/
def ringCoeffMatrix : C.M →+* C.unitary.R :=
  C.unitary.matrixCoordinates.toRingHom.comp (Matrix.scalar (Fin n))

theorem ringCoeffMatrix_component (m : C.M) (w : C.unitary.W) :
    C.ringCoeffMatrix m w = Matrix.diagonal fun _ : Fin n => m w := by
  ext i j
  change Matrix.diagonal (fun _ => m) i j w = _
  by_cases h : i = j <;> simp [h]

theorem ringCoeffMatrix_mul_entry (m : C.M) (Y : C.unitary.R) (w : C.unitary.W)
    (i j : Fin n) : (C.ringCoeffMatrix m * Y) w i j = m w * Y w i j := by
  change (C.ringCoeffMatrix m w * Y w) i j = _
  rw [C.ringCoeffMatrix_component, Matrix.diagonal_mul]

theorem mul_ringCoeffMatrix_entry (m : C.M) (Y : C.unitary.R) (w : C.unitary.W)
    (i j : Fin n) : (Y * C.ringCoeffMatrix m) w i j = Y w i j * m w := by
  change (Y w * C.ringCoeffMatrix m w) i j = _
  rw [C.ringCoeffMatrix_component, Matrix.mul_diagonal]

theorem ringCoeffMatrix_commute (m : C.M) (Y : C.unitary.R) :
    C.ringCoeffMatrix m * Y = Y * C.ringCoeffMatrix m := by
  funext w i j
  rw [ringCoeffMatrix_mul_entry, mul_ringCoeffMatrix_entry, mul_comm]

theorem adjoint_ringCoeffMatrix (m : C.M) :
    C.adjoint (C.ringCoeffMatrix m) =
      C.ringCoeffMatrix (C.unitary.coefficientConjugation m) := by
  funext w i j
  rw [C.adjoint_entry, C.ringCoeffMatrix_component, C.ringCoeffMatrix_component,
    Matrix.diagonal_apply, Matrix.diagonal_apply]
  by_cases h : i = j
  · subst h
    rw [ite_eq_left rfl, ite_eq_left rfl]
    rfl
  · rw [ite_eq_right fun h' => h (Fin.rev_injective h').symm, ite_eq_right h, map_zero]

theorem ringCoeffMatrix_mul_mem_ringSupportSubmodule (m : C.M)
    {Q : C.unitary.W → Fin n → Fin n → Prop} {Y : C.unitary.R}
    (hY : Y ∈ C.ringSupportSubmodule Q) : C.ringCoeffMatrix m * Y ∈ C.ringSupportSubmodule Q := by
  intro w i j h
  rw [ringCoeffMatrix_mul_entry, hY w i j h, mul_zero]

variable (P : StandardLeviShape C.unitary)

theorem ringUpperBlocks_eq_bot_of_le {r : ℕ} (hr : n ≤ r) : C.ringUpperBlocks P r = ⊥ := by
  refine C.ringBlockSupport_eq_bot P fun w a b h => ?_
  have hb := b.isLt
  have hl := C.ring_length_blocks_le P w
  omega

section Skew

variable [Invertible (2 : S)] (e : C.Mˣ) (he : C.unitary.coefficientConjugation (e : C.M) = -e)

include he in
/-- A layer is the sum of its skew-adjoint part and `e` times its skew-adjoint part. -/
theorem ringLayerBlocks_eq_ringSkewLayer_sup (r : ℕ) :
    C.ringLayerBlocks P r =
      C.ringSkewLayer P r ⊔
        (C.ringSkewLayer P r).map (LinearMap.mulLeft S (C.ringCoeffMatrix e)) := by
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
    have hYadj : C.adjoint Y ∈ C.ringLayerBlocks P r := C.adjoint_mem_ringLayerBlocks P hY
    let A : C.unitary.R := (⅟2 : S) • (Y - C.adjoint Y)
    let H : C.unitary.R := (⅟2 : S) • (Y + C.adjoint Y)
    let Z : C.unitary.R := C.ringCoeffMatrix ↑e⁻¹ * H
    have hA : A ∈ C.ringSkewLayer P r := by
      refine ⟨Submodule.smul_mem _ _ (sub_mem hY hYadj), C.mem_ringSkewSubmodule.mpr ?_⟩
      change C.adjoint.linear ((⅟2 : S) • (Y - C.adjoint.linear Y)) = _
      rw [map_smul, map_sub]
      change (⅟2 : S) • (C.adjoint Y - C.adjoint (C.adjoint Y)) = _
      rw [C.adjoint.apply_apply, ← smul_neg, neg_sub]
    have hH : H ∈ C.ringLayerBlocks P r := Submodule.smul_mem _ _ (add_mem hY hYadj)
    have hHadj : C.adjoint H = H := by
      change C.adjoint.linear ((⅟2 : S) • (Y + C.adjoint.linear Y)) = _
      rw [map_smul, map_add]
      change (⅟2 : S) • (C.adjoint Y + C.adjoint (C.adjoint Y)) = _
      rw [C.adjoint.apply_apply, add_comm]
    have hZ : Z ∈ C.ringSkewLayer P r := by
      refine ⟨C.ringCoeffMatrix_mul_mem_ringSupportSubmodule _ hH,
        C.mem_ringSkewSubmodule.mpr ?_⟩
      change C.adjoint (C.ringCoeffMatrix ↑e⁻¹ * H) = -(C.ringCoeffMatrix ↑e⁻¹ * H)
      rw [C.adjoint.apply_mul, hHadj, C.adjoint_ringCoeffMatrix, hσinv, map_neg, mul_neg,
        ← C.ringCoeffMatrix_commute]
    have hεZ : C.ringCoeffMatrix e * Z = H := by
      change C.ringCoeffMatrix e * (C.ringCoeffMatrix ↑e⁻¹ * H) = H
      rw [← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]
    have hsum : Y = A + C.ringCoeffMatrix e * Z := by
      rw [hεZ]
      change Y = (⅟2 : S) • (Y - C.adjoint Y) + (⅟2 : S) • (Y + C.adjoint Y)
      rw [← smul_add, sub_add_add_cancel, ← two_smul S Y, smul_smul, invOf_mul_self, one_smul]
    rw [hsum]
    exact Submodule.add_mem_sup hA ⟨Z, hZ, rfl⟩
  · refine sup_le inf_le_left ?_
    rintro _ ⟨Z, hZ, rfl⟩
    exact C.ringCoeffMatrix_mul_mem_ringSupportSubmodule _ hZ.1

include he in
theorem disjoint_ringSkewLayer_map (r : ℕ) :
    Disjoint (C.ringSkewLayer P r)
      ((C.ringSkewLayer P r).map (LinearMap.mulLeft S (C.ringCoeffMatrix e))) := by
  rw [Submodule.disjoint_def]
  rintro _ hY ⟨Z, hZ, rfl⟩
  change C.ringCoeffMatrix e * Z ∈ C.ringSkewLayer P r at hY
  change C.ringCoeffMatrix e * Z = 0
  have h1 : C.adjoint (C.ringCoeffMatrix e * Z) = -(C.ringCoeffMatrix e * Z) :=
    C.mem_ringSkewSubmodule.mp hY.2
  have h2 : C.adjoint (C.ringCoeffMatrix e * Z) = C.ringCoeffMatrix e * Z := by
    rw [C.adjoint.apply_mul, C.mem_ringSkewSubmodule.mp hZ.2, C.adjoint_ringCoeffMatrix, he,
      map_neg, neg_mul_neg, C.ringCoeffMatrix_commute]
  have h3 : (2 : S) • (C.ringCoeffMatrix e * Z) = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h2]
    rw [h1, neg_add_cancel]
  rw [← one_smul S (C.ringCoeffMatrix e * Z), ← invOf_mul_self (2 : S), ← smul_smul, h3,
    smul_zero]

variable (k : Type*) [Field k] [Algebra k S] [Module k C.unitary.R]
  [IsScalarTower k S C.unitary.R]

include he in
/-- Over `k`: a layer is the sum of its skew-adjoint part and `e` times its skew-adjoint
part. -/
theorem ringLayerBlocks_restrictScalars_eq_sup (r : ℕ) :
    (C.ringLayerBlocks P r).restrictScalars k =
      (C.ringSkewLayer P r).restrictScalars k ⊔
        ((C.ringSkewLayer P r).restrictScalars k).map
          ((LinearMap.mulLeft S (C.ringCoeffMatrix e)).restrictScalars k) := by
  rw [C.ringLayerBlocks_eq_ringSkewLayer_sup P e he r, Submodule.restrictScalars_sup]
  congr 1

include he in
/-- The `k`-determinant of an endomorphism commuting with `e` on a layer is the square of its
`k`-determinant on the skew-adjoint part of the layer. -/
theorem det_restrict_ringLayerBlocks [FiniteDimensional k C.unitary.R] (r : ℕ)
    (f : C.unitary.R →ₗ[k] C.unitary.R)
    (hcomm : ∀ Y, f (C.ringCoeffMatrix e * Y) = C.ringCoeffMatrix e * f Y)
    (hskew : ∀ Y ∈ (C.ringSkewLayer P r).restrictScalars k,
      f Y ∈ (C.ringSkewLayer P r).restrictScalars k)
    (hlayer : ∀ Y ∈ (C.ringLayerBlocks P r).restrictScalars k,
      f Y ∈ (C.ringLayerBlocks P r).restrictScalars k) :
    LinearMap.det (f.restrict hlayer) = LinearMap.det (f.restrict hskew) ^ 2 := by
  have hsplit := C.ringLayerBlocks_restrictScalars_eq_sup P e he k r
  set φ : C.unitary.R →ₗ[k] C.unitary.R :=
    (LinearMap.mulLeft S (C.ringCoeffMatrix e)).restrictScalars k with hφ
  have h' : ∀ Y ∈ (C.ringSkewLayer P r).restrictScalars k ⊔
      ((C.ringSkewLayer P r).restrictScalars k).map φ,
      f Y ∈ (C.ringSkewLayer P r).restrictScalars k ⊔
        ((C.ringSkewLayer P r).restrictScalars k).map φ := by
    rw [← hsplit]
    exact hlayer
  rw [det_restrict_congr f hsplit hlayer h']
  refine det_restrict_sup_map f φ ?_ hcomm hskew ?_ h'
  · intro Y Y' h
    exact (e.isUnit.map C.ringCoeffMatrix).mul_left_cancel h
  · have hd := C.disjoint_ringSkewLayer_map P e he r
    rw [← Submodule.disjoint_restrictScalars_iff k] at hd
    convert hd using 1
    ext Y
    simp only [Submodule.restrictScalars_mem, Submodule.mem_map, hφ,
      LinearMap.coe_restrictScalars]

end Skew

variable (k : Type*) [Field k] [Algebra k S] [Module k C.unitary.R]
  [IsScalarTower k S C.unitary.R]

/-- The `k`-determinant on the blocks at distance at least `r + 1` is the product of the
`k`-determinants on the layers at distances `r + 1, …, n`. -/
theorem det_restrict_ringUpperBlocks [FiniteDimensional k C.unitary.R]
    (f : C.unitary.R →ₗ[k] C.unitary.R)
    (hupper : ∀ r, ∀ Y ∈ (C.ringUpperBlocks P r).restrictScalars k,
      f Y ∈ (C.ringUpperBlocks P r).restrictScalars k)
    (hlayer : ∀ r, ∀ Y ∈ (C.ringLayerBlocks P r).restrictScalars k,
      f Y ∈ (C.ringLayerBlocks P r).restrictScalars k) (r : ℕ) :
    LinearMap.det (f.restrict (hupper r)) =
      ∏ j ∈ Finset.Ico r n, LinearMap.det (f.restrict (hlayer j)) := by
  obtain ⟨m, hm⟩ : ∃ m, m = n - r := ⟨_, rfl⟩
  induction m generalizing r with
  | zero =>
    rw [Finset.Ico_eq_empty (by omega), Finset.prod_empty]
    have hbot := C.ringUpperBlocks_eq_bot_of_le P (r := r) (by omega)
    have : Subsingleton ((C.ringUpperBlocks P r).restrictScalars k) := by
      rw [hbot, Submodule.restrictScalars_bot]
      infer_instance
    exact LinearMap.det_eq_one_of_subsingleton _
  | succ m ih =>
    have hr : r < n := by omega
    rw [Finset.prod_eq_prod_Ico_succ_bot hr, ← ih (r + 1) (by omega)]
    have hsplit : (C.ringUpperBlocks P r).restrictScalars k =
        (C.ringLayerBlocks P r).restrictScalars k ⊔
          (C.ringUpperBlocks P (r + 1)).restrictScalars k := by
      rw [C.ringUpperBlocks_eq_layer_sup P r, Submodule.restrictScalars_sup]
    have h' : ∀ Y ∈ (C.ringLayerBlocks P r).restrictScalars k ⊔
          (C.ringUpperBlocks P (r + 1)).restrictScalars k,
        f Y ∈ (C.ringLayerBlocks P r).restrictScalars k ⊔
          (C.ringUpperBlocks P (r + 1)).restrictScalars k := by
      rw [← hsplit]
      exact hupper r
    have hdisj : Disjoint ((C.ringLayerBlocks P r).restrictScalars k)
        ((C.ringUpperBlocks P (r + 1)).restrictScalars k) :=
      (Submodule.disjoint_restrictScalars_iff k).mpr (C.disjoint_ringLayerBlocks_ringUpperBlocks P r)
    rw [det_restrict_congr f hsplit (hupper r) h',
      det_restrict_sup f hdisj (hlayer r) (hupper (r + 1)) h']

end SimilitudeModel

end Langlands.BaseChange.Unitary
