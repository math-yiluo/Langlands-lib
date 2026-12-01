import Langlands.BaseChange.GeneralLinearAdjointLowerMinor
import Langlands.BaseChange.GeneralLinearSplitWeylDiscriminant
import Langlands.Representation.RankinSelberg.FiniteCauchyBinet
import Mathlib.Topology.Order.Lattice

/-! # A discriminant lower bound for projected adjoint minors -/

noncomputable section

namespace Langlands.BaseChange

open Matrix JacquetLanglands
open Langlands.GeneralLinear.Iwasawa (diagonalUnits)

universe u

private abbrev Position (n : ℕ) := Fin n × Fin n

variable {F : Type u} [Field F] {n : ℕ}

/-- A maximal minor obtained by projecting the adjoint defect to the strictly
lower matrix units and selecting distinct coordinate columns. -/
def adjointDefectLowerMinor (g : GeneralLinear n F)
    (e : LowerMatrixEntry n ↪ Position n) : Matrix (LowerMatrixEntry n) (LowerMatrixEntry n) F :=
  (adjointDefectMatrix g).submatrix Subtype.val e

private def adjointMatrix (g : GeneralLinear n F) : Matrix (Position n) (Position n) F :=
  LinearMap.toMatrix (Matrix.stdBasis F (Fin n) (Fin n)) (Matrix.stdBasis F (Fin n) (Fin n))
    (linearAdjoint g)

private theorem adjointMatrix_apply (g : GeneralLinear n F) (p q : Position n) :
    adjointMatrix g p q = g p.1 q.1 * g⁻¹ q.2 p.2 := by
  have h : adjointDefectMatrix g = adjointMatrix g - 1 := by
    rw [adjointDefectMatrix, adjointDefect, map_sub, LinearMap.toMatrix_id, adjointMatrix]
  have he := adjointDefectMatrix_apply g p q
  rw [h, Matrix.sub_apply] at he
  exact sub_left_injective he

private def selectedPosition (w : Equiv.Perm (Fin n)) (j : LowerMatrixEntry n) : Position n :=
  (w.symm j.val.1, w.symm j.val.2)

private def adjointColumns (g : GeneralLinear n F) (w : Equiv.Perm (Fin n)) :
    Matrix (Position n) (LowerMatrixEntry n) F :=
  (adjointMatrix g).submatrix id (selectedPosition w)

private def ratioDefect (a : Fin n → Fˣ) (p : Position n) : F :=
  (a p.1 : F) / (a p.2 : F) - 1

private theorem adjointDefectMatrix_diag (a : Fin n → Fˣ) :
    adjointDefectMatrix (diagonalUnits a) = Matrix.diagonal (ratioDefect a) := by
  ext p q
  rw [adjointDefectMatrix_apply]
  change (diagonal fun i => (a i : F)) p.1 q.1 *
      (diagonal fun j => (↑((a j)⁻¹) : F)) q.2 p.2 - (1 : Matrix _ _ F) p q = _
  by_cases h₁ : p.1 = q.1 <;> by_cases h₂ : q.2 = p.2 <;>
    simp [Matrix.diagonal_apply, Matrix.one_apply, ratioDefect, Prod.ext_iff,
      h₁, h₂, eq_comm (a := p.2), div_eq_mul_inv]

private theorem adjointDefectMatrix_mul_adjointMatrix (g d : GeneralLinear n F) :
    adjointDefectMatrix (g * d * g⁻¹) * adjointMatrix g =
      adjointMatrix g * adjointDefectMatrix d := by
  simp only [adjointDefectMatrix, adjointMatrix, ← LinearMap.toMatrix_mul]
  congr 1
  ext X : 1
  simp only [Module.End.mul_apply, adjointDefect_apply, linearAdjoint_apply, map_sub]
  simp only [_root_.mul_inv_rev, inv_inv, Units.val_mul]
  simp only [mul_assoc, Units.inv_mul_cancel_left]

private theorem projected_adjointDefect_mul_columns
    (g : GeneralLinear n F) (a : Fin n → Fˣ) (w : Equiv.Perm (Fin n)) :
    (adjointDefectMatrix (g * diagonalUnits a * g⁻¹)).submatrix Subtype.val id *
        adjointColumns g w =
      adjointLowerMinor g w * Matrix.diagonal (ratioDefect a ∘ selectedPosition w) := by
  rw [adjointColumns, ← Matrix.submatrix_mul _ _ Subtype.val id _ Function.bijective_id,
    adjointDefectMatrix_mul_adjointMatrix, adjointDefectMatrix_diag]
  ext i j
  rw [Matrix.submatrix_apply, Matrix.mul_diagonal, Matrix.mul_diagonal, adjointMatrix_apply]
  rfl

variable {K : Type u} [NormedField K]

private theorem sqrt_norm_discriminant_le_product (a : Fin n → Kˣ) (R : ℝ) (hR : 0 ≤ R)
    (hRatio : ∀ i j, ‖(a i : K)‖ / ‖(a j : K)‖ ≤ R) (w : Equiv.Perm (Fin n)) :
    Real.sqrt ‖weylDiscriminant (diagonalUnits a)‖ ≤
      Real.sqrt (R ^ Fintype.card (LowerMatrixEntry n)) *
        ∏ j : LowerMatrixEntry n, ‖ratioDefect a (selectedPosition w j)‖ := by
  let S : Finset (Position n) := Finset.univ.filter fun p => p.1 ≠ p.2
  let L : Finset (Position n) := Finset.univ.filter fun p => p.2 < p.1
  let U : Finset (Position n) := Finset.univ.filter fun p => p.1 < p.2
  let f (p : Position n) : ℝ := ‖ratioDefect a (w.symm p.1, w.symm p.2)‖
  have hpart : S = L ∪ U := by
    ext p
    simp only [S, L, U, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ne_iff_lt_or_gt.trans or_comm
  have hdisj : Disjoint L U := by
    refine Finset.disjoint_left.mpr fun p hp hq => ?_
    exact (by simpa [L] using hp : p.2 < p.1).asymm (by simpa [U] using hq)
  have hnorm : ‖weylDiscriminant (diagonalUnits a)‖ = ∏ p ∈ S, f p := by
    rw [weylDiscriminant_diagonalUnits, norm_prod]
    refine Finset.prod_equiv (Equiv.prodCongr w w) (fun p => by simp [S, Finset.mem_offDiag, w.injective.eq_iff]) ?_
    intro p _
    simp [f, ratioDefect, norm_sub_rev]
  have hswap : (∏ p ∈ U, f p) = ∏ p ∈ L, f p.swap :=
    Finset.prod_equiv (Equiv.prodComm _ _) (fun p => by simp [U, L]) (fun _ _ => rfl)
  have hpoint (p : Position n) : f p.swap ≤ R * f p := by
    let x : K := a (w.symm p.1)
    let y : K := a (w.symm p.2)
    have hx : x ≠ 0 := Units.ne_zero _
    have hy : y ≠ 0 := Units.ne_zero _
    have hxy : y / x - 1 = -(x / y - 1) * (y / x) := by
      field_simp
      ring
    change ‖y / x - 1‖ ≤ R * ‖x / y - 1‖
    rw [hxy, norm_mul, norm_neg, norm_div, mul_comm]
    exact mul_le_mul_of_nonneg_right (hRatio _ _) (norm_nonneg _)
  let A : ℝ := ∏ j : LowerMatrixEntry n, ‖ratioDefect a (selectedPosition w j)‖
  have hA : 0 ≤ A := Finset.prod_nonneg fun _ _ => norm_nonneg _
  have hL : (∏ p ∈ L, f p) = A := Finset.prod_subtype L (by simp [L]) f
  have hcard : L.card = Fintype.card (LowerMatrixEntry n) := by
    simp [L, LowerMatrixEntry, Fintype.card_subtype]
  have hU : ∏ p ∈ U, f p ≤ R ^ Fintype.card (LowerMatrixEntry n) * A := by
    rw [hswap, ← hcard, ← hL, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun p _ => hpoint p
  rw [hnorm, hpart, Finset.prod_union hdisj, hL]
  refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hU hA)).trans_eq ?_
  rw [show A * (R ^ Fintype.card (LowerMatrixEntry n) * A) =
    R ^ Fintype.card (LowerMatrixEntry n) * A ^ 2 by ring,
    Real.sqrt_mul (pow_nonneg hR _), Real.sqrt_sq hA]

private theorem norm_det_mul_le_of_column_bounds
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [LinearOrder κ] [Nonempty (ι ↪ κ)]
    (A : Matrix ι κ K) (B : Matrix κ ι K) {C : ℝ} (hC : 0 ≤ C)
    (hB : ∀ e : ι ↪ κ, ‖(B.submatrix e id).det‖ ≤ C) :
    ∃ e : ι ↪ κ, ‖(A * B).det‖ ≤
      (Fintype.card {s : Finset κ // s.card = Fintype.card ι} : ℝ) *
        (C * ‖(A.submatrix id e).det‖) := by
  classical
  let m := Fintype.card ι
  let reindex : Fin m ≃ ι := (Fintype.equivFin ι).symm
  let A' := A.submatrix reindex id
  let B' := B.submatrix id reindex
  have hdet : (A * B).det = (A' * B').det := by
    rw [← Matrix.det_submatrix_equiv_self reindex (A * B),
      Matrix.submatrix_mul A B reindex id reindex Function.bijective_id]
  let a (e : ι ↪ κ) := ‖(A.submatrix id e).det‖
  obtain ⟨e, _, he⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty a
  have hle (f : ι ↪ κ) : a f ≤ a e := by
    rw [← he]
    exact Finset.le_sup' a (Finset.mem_univ f)
  refine ⟨e, ?_⟩
  rw [hdet, Langlands.GeneralLinear.Spherical.det_rectangular_mul]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : {s : Finset κ // s.card = m}, C * a e := by
      apply Finset.sum_le_sum
      intro s _
      let f : Fin m ↪ κ := (s.val.orderEmbOfFin s.property).toEmbedding
      let f' : ι ↪ κ := reindex.symm.toEmbedding.trans f
      have hA' : (A'.submatrix id f).det = (A.submatrix id f').det := by
        rw [← Matrix.det_submatrix_equiv_self reindex (A.submatrix id f')]
        congr 1
        exact Matrix.ext fun i j => by simp [A', f']
      have hB' : (B'.submatrix f id).det = (B.submatrix f' id).det := by
        rw [← Matrix.det_submatrix_equiv_self reindex (B.submatrix f' id)]
        congr 1
        exact Matrix.ext fun i j => by simp [B', f']
      change ‖(A'.submatrix id f).det * (B'.submatrix f id).det‖ ≤ C * a e
      rw [norm_mul, hA', hB', mul_comm]
      exact mul_le_mul (hB f') (hle f') (norm_nonneg _) hC
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private theorem continuous_adjointColumns (w : Equiv.Perm (Fin n)) :
    Continuous (fun g : GeneralLinear n K => adjointColumns g w) := by
  apply continuous_matrix
  intro p j
  change Continuous (fun g => adjointMatrix g p (selectedPosition w j))
  simp only [adjointMatrix_apply]
  exact (Units.continuous_val.matrix_elem _ _).mul
    ((Units.continuous_val.comp continuous_inv).matrix_elem _ _)

private theorem continuous_adjointLowerMinor (w : Equiv.Perm (Fin n)) :
    Continuous (fun g : GeneralLinear n K => adjointLowerMinor g w) := by
  apply continuous_matrix
  intro i j
  simpa only [adjointLowerMinor, adjointColumns, Matrix.submatrix_apply, id_eq,
    adjointMatrix_apply, selectedPosition] using
    (continuous_adjointColumns (K := K) w).matrix_elem i.val j

/-- On a compact set of splitting frames and with a common bound on eigenvalue
norm ratios, some projected adjoint minor dominates the square-root discriminant
up to one constant. -/
def GeneralLinearProjectedAdjointDiscriminantBoundStatement : Prop :=
  ∀ (K : Type u) [NormedField K] (n : ℕ) (S : Set (GeneralLinear n K)), IsCompact S →
    ∀ R : ℝ, 1 ≤ R →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ g ∈ S, ∀ a : Fin n → Kˣ,
        (∀ i j, ‖(a i : K)‖ / ‖(a j : K)‖ ≤ R) →
        ∃ e : LowerMatrixEntry n ↪ Position n,
          Real.sqrt ‖weylDiscriminant (diagonalUnits a)‖ ≤
            C * ‖(adjointDefectLowerMinor (g * diagonalUnits a * g⁻¹) e).det‖

theorem generalLinearProjectedAdjointDiscriminantBound :
    GeneralLinearProjectedAdjointDiscriminantBoundStatement.{u} := by
  intro K _ n S hS R hR
  classical
  let : Nonempty (LowerMatrixEntry n ↪ Position n) := ⟨⟨Subtype.val, Subtype.val_injective⟩⟩
  let : LinearOrder (Position n) := LinearOrder.lift' toLex toLex.injective
  let d (g : GeneralLinear n K) (w : Equiv.Perm (Fin n)) := ‖(adjointLowerMinor g w).det‖
  let D (g : GeneralLinear n K) := Finset.univ.sup' Finset.univ_nonempty (d g)
  have hDc : Continuous D := Continuous.finset_sup'_apply _ fun w _ =>
    (continuous_adjointLowerMinor w).matrix_det.norm
  have hDpos (g : GeneralLinear n K) : 0 < D g := by
    obtain ⟨w, hw⟩ := generalLinearAdjointLowerMinor K n g
    exact (norm_pos_iff.mpr hw).trans_le (Finset.le_sup' (d g) (Finset.mem_univ w))
  obtain ⟨c, hc, hcl⟩ := hS.exists_forall_le' hDc.continuousOn fun g _ => hDpos g
  let P := Equiv.Perm (Fin n) × (LowerMatrixEntry n ↪ Position n)
  let b (g : GeneralLinear n K) (p : P) := ‖((adjointColumns g p.1).submatrix p.2 id).det‖
  let B (g : GeneralLinear n K) := Finset.univ.sup' Finset.univ_nonempty (b g)
  have hBc : Continuous B := by
    apply Continuous.finset_sup'_apply
    intro p _
    refine Continuous.norm (Continuous.matrix_det (continuous_matrix fun i j => ?_))
    exact (continuous_adjointColumns p.1).matrix_elem (p.2 i) j
  obtain ⟨M, hM⟩ := hS.bddAbove_image hBc.continuousOn
  let N : ℝ := Fintype.card {s : Finset (Position n) // s.card = Fintype.card (LowerMatrixEntry n)}
  let L : ℝ := Real.sqrt (R ^ Fintype.card (LowerMatrixEntry n))
  refine ⟨(L / c) * N * max 0 M, by positivity, ?_⟩
  intro g hg a ha
  obtain ⟨w, _, hw⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (d g)
  have hd : c ≤ d g w := (hcl g hg).trans_eq hw
  let t := g * diagonalUnits a * g⁻¹
  let A := (adjointDefectMatrix t).submatrix (Subtype.val : LowerMatrixEntry n → Position n) id
  have hb (e : LowerMatrixEntry n ↪ Position n) : b g (w, e) ≤ max 0 M := by
    exact (Finset.le_sup' (b g) (Finset.mem_univ (w, e))).trans
      ((hM (Set.mem_image_of_mem B hg)).trans (le_max_right 0 M))
  obtain ⟨e, he⟩ := norm_det_mul_le_of_column_bounds A (adjointColumns g w)
    (le_max_left 0 M) hb
  have hdet : ‖(A * adjointColumns g w).det‖ =
      d g w * ∏ j : LowerMatrixEntry n, ‖ratioDefect a (selectedPosition w j)‖ := by
    rw [show A * adjointColumns g w =
      adjointLowerMinor g w * Matrix.diagonal (ratioDefect a ∘ selectedPosition w) from
        projected_adjointDefect_mul_columns g a w,
      Matrix.det_mul, Matrix.det_diagonal, norm_mul, norm_prod]
    rfl
  refine ⟨e, (sqrt_norm_discriminant_le_product a R (zero_le_one.trans hR) ha w).trans ?_⟩
  calc
    _ = (L / c) * (c * ∏ j : LowerMatrixEntry n, ‖ratioDefect a (selectedPosition w j)‖) := by
      rw [← mul_assoc, div_mul_cancel₀ L hc.ne']
    _ ≤ (L / c) * ‖(A * adjointColumns g w).det‖ := by
      rw [hdet]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hd (Finset.prod_nonneg fun _ _ => norm_nonneg _))
        (div_nonneg (Real.sqrt_nonneg _) hc.le)
    _ ≤ (L / c) * (N * (max 0 M * ‖(adjointDefectLowerMinor t e).det‖)) :=
      mul_le_mul_of_nonneg_left he (div_nonneg (Real.sqrt_nonneg _) hc.le)
    _ = _ := by ring

end Langlands.BaseChange
