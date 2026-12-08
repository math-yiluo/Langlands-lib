import Langlands.Covering.KazhdanPatterson.KPComplexOpenCellSection
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Langlands.Analysis.DominatedHolomorphicIntegral

/-!
# The open-cell family along the Jacquet integrand

The Jacquet integral evaluates a section at the points `w₀⁻¹ n(x)`, where `n(x)` is the upper
unipotent matrix with coordinates `x` (`kpComplexCoordinateJacquetIntegrand`). This module computes
the open-cell data of `Langlands.Covering.KazhdanPatterson.KPComplexOpenCellSection` at these
points:

* `tailMinor_jacquetPoint`: the minor of the rows `m, …, r - 1` of `w₀⁻¹ n(x)` in the first
  `r - m` columns is the sign of the reversal of these rows, so `w₀⁻¹ n(x)` lies in the open cell
  (`isCell_jacquetPoint`);
* `cellCoord_jacquetPoint`: the Cramer coordinates of `w₀⁻¹ n(x)` are `x`;
* `continuous_jacquetPoint`: the point depends continuously on `x`.

It then studies the Jacquet integral of the family:

* `jacquetIntegrand_openCellSection`: the integrand of `openCellSection k ε φ s` is
  `φ(x) · jacquetWeight k ε s x`, with a weight continuous in `(s, x)` and entire in `s`;
* `jacquetIntegral_openCellSection`: for a bump function `φ` the integral converges for every `s`
  and is an entire function of `s` (`Langlands.Analysis.dominatedHolomorphicIntegral`);
* `exists_jacquetIntegral_ne_zero`: for every `s₀` there are thresholds `ε > 0` and a bump function
  `φ` such that the integral is entire and does not vanish at `s₀`.
-/

noncomputable section

open Matrix Filter Topology
open scoped ComplexConjugate ContDiff Matrix.Norms.Operator

set_option autoImplicit false

namespace Langlands.KazhdanPatterson.KPComplexOpenCell

open Langlands.Archimedean Langlands.Archimedean.ComplexDuality Langlands.GeneralLinear

variable {r : ℕ}

/-! ## The point `w₀⁻¹ n(x)` -/

theorem isInversionRoot_revPerm (p q : Fin r) :
    IsInversionRoot (Fin.revPerm : Equiv.Perm (Fin r)) (p, q) ↔ p < q := by
  simp [IsInversionRoot, Equiv.Perm.inv_def, Fin.rev_lt_rev]

/-- The point `w₀⁻¹ n(x)` at which the Jacquet integrand evaluates a section. -/
def jacquetPoint (x : InversionRoot (Fin.revPerm : Equiv.Perm (Fin r)) → ℂ) :
    Langlands.GeneralLinear r ℂ :=
  (GeneralLinear.permutation r ℂ Fin.revPerm)⁻¹ *
    ((inversionCoordinates (F := ℂ) Fin.revPerm).symm x).val

/-- The entry `(p, q)` of the upper unipotent matrix `n(x)`. -/
def unipotentEntry (x : InversionRoot (Fin.revPerm : Equiv.Perm (Fin r)) → ℂ) (p q : Fin r) : ℂ :=
  if h : p < q then x ⟨(p, q), (isInversionRoot_revPerm p q).mpr h⟩ else if p = q then 1 else 0

theorem jacquetPoint_entry (x : InversionRoot (Fin.revPerm : Equiv.Perm (Fin r)) → ℂ)
    (i j : Fin r) :
    (jacquetPoint x : Matrix (Fin r) (Fin r) ℂ) i j = unipotentEntry x (Fin.rev i) j := by
  rw [jacquetPoint, GeneralLinear.permutation_inv, GeneralLinear.permutation_mul_entry, inv_inv,
    inversionCoordinates_symm_entry, Fin.revPerm_apply, unipotentEntry]
  by_cases h : Fin.rev i < j
  · have h' := (isInversionRoot_revPerm _ _).mpr h
    simp only [h, h', ↓reduceDIte]
  · have h' : ¬ IsInversionRoot (Fin.revPerm : Equiv.Perm (Fin r)) (Fin.rev i, j) :=
      fun h' => h ((isInversionRoot_revPerm _ _).mp h')
    simp only [h, h', ↓reduceDIte]

theorem unipotentEntry_of_lt (x : InversionRoot (Fin.revPerm : Equiv.Perm (Fin r)) → ℂ)
    {p q : Fin r} (h : q < p) : unipotentEntry x p q = 0 := by
  simp [unipotentEntry, lt_asymm h, ne_of_gt h]

theorem unipotentEntry_self (x : InversionRoot (Fin.revPerm : Equiv.Perm (Fin r)) → ℂ)
    (p : Fin r) : unipotentEntry x p p = 1 := by
  simp [unipotentEntry]

theorem continuous_jacquetPoint :
    Continuous fun x : InversionRoot (Fin.revPerm : Equiv.Perm (Fin r)) → ℂ =>
      (jacquetPoint x : Matrix (Fin r) (Fin r) ℂ) := by
  refine continuous_matrix fun i j => ?_
  simp only [jacquetPoint_entry, unipotentEntry]
  by_cases h : Fin.rev i < j
  · simp only [h, dite_true]
    exact continuous_apply _
  · simp only [h, dite_false]
    exact continuous_const

/-! ## Minors of `w₀⁻¹ n(x)` -/

/-- The reversal `i ↦ m + (r - 1 - i)` of the rows `m, …, r - 1`. -/
def tailReverse (m : ℕ) : Equiv.Perm {j : Fin r // m ≤ (j : ℕ)} :=
  Function.Involutive.toPerm
    (fun i => ⟨⟨m + (r - 1 - (i : ℕ)), by have := i.1.isLt; have := i.2; omega⟩, by simp⟩)
    (by
      intro i
      apply Subtype.ext
      apply Fin.ext
      simp only
      have := i.1.isLt
      have := i.2
      omega)

/-- The row `i - m` of `n(x)`, for a row `i ≥ m`. -/
def tailLow (m : ℕ) (i : {j : Fin r // m ≤ (j : ℕ)}) : Fin r :=
  ⟨(i : ℕ) - m, lt_of_le_of_lt (Nat.sub_le _ _) i.1.isLt⟩

theorem rev_tailReverse (m : ℕ) (i : {j : Fin r // m ≤ (j : ℕ)}) :
    Fin.rev ((tailReverse m i : {j : Fin r // m ≤ (j : ℕ)}) : Fin r) = tailLow m i := by
  apply Fin.ext
  rw [Fin.val_rev]
  show r - (m + (r - 1 - (i : ℕ)) + 1) = (i : ℕ) - m
  have := i.1.isLt
  have := i.2
  omega

theorem sign_mul_self {ι : Type*} [DecidableEq ι] [Fintype ι] (σ : Equiv.Perm ι) :
    (Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign σ : ℂ) = 1 := by
  rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
  simp

/-- A minor of the rows `m, …, r - 1` of `w₀⁻¹ n(x)` whose reversed rows are upper triangular. -/
theorem tailMinorWith_jacquetPoint (x : InversionRoot (Fin.revPerm : Equiv.Perm (Fin r)) → ℂ)
    (m : ℕ) (c : {j : Fin r // m ≤ (j : ℕ)} → Fin r)
    (hc : ∀ i j : {j : Fin r // m ≤ (j : ℕ)}, j < i → (c j : ℕ) < (i : ℕ) - m) :
    tailMinorWith m c (jacquetPoint x : Matrix (Fin r) (Fin r) ℂ) =
      (Equiv.Perm.sign (tailReverse (r := r) m) : ℂ) *
        ∏ i : {j : Fin r // m ≤ (j : ℕ)}, unipotentEntry x (tailLow m i) (c i) := by
  set y := (jacquetPoint x : Matrix (Fin r) (Fin r) ℂ)
  have hperm := Matrix.det_permute (tailReverse (r := r) m) ((tailRows m y).submatrix id c)
  have hA : ((tailRows m y).submatrix id c).submatrix (tailReverse m) id =
      Matrix.of fun i j => unipotentEntry x (tailLow m i) (c j) := by
    ext i j
    simp only [Matrix.submatrix_apply, tailRows, Matrix.of_apply, id, y, jacquetPoint_entry,
      rev_tailReverse]
  have htri : (Matrix.of fun i j : {j : Fin r // m ≤ (j : ℕ)} =>
      unipotentEntry x (tailLow m i) (c j)).IsUpperTriangular := by
    intro i j hji
    rw [Matrix.of_apply]
    apply unipotentEntry_of_lt
    rw [Fin.lt_def]
    exact hc i j hji
  rw [hA, Matrix.det_of_isUpperTriangular htri] at hperm
  simp only [Matrix.of_apply] at hperm
  rw [tailMinorWith, hperm, ← mul_assoc, sign_mul_self, one_mul]

theorem tailMinor_jacquetPoint (x : InversionRoot (Fin.revPerm : Equiv.Perm (Fin r)) → ℂ)
    (m : ℕ) :
    tailMinor m (jacquetPoint x : Matrix (Fin r) (Fin r) ℂ) =
      (Equiv.Perm.sign (tailReverse (r := r) m) : ℂ) := by
  rw [tailMinor, tailMinorWith_jacquetPoint x m (firstCols m)]
  · rw [Finset.prod_eq_one, mul_one]
    intro i _
    have : firstCols m i = tailLow m i := rfl
    rw [this, unipotentEntry_self]
  · intro i j hji
    simp only [firstCols]
    have := j.2
    have : (j : ℕ) < (i : ℕ) := hji
    omega

theorem isCell_jacquetPoint (x : InversionRoot (Fin.revPerm : Equiv.Perm (Fin r)) → ℂ) :
    IsCell (jacquetPoint x : Matrix (Fin r) (Fin r) ℂ) := by
  intro m
  rw [tailMinor_jacquetPoint]
  intro h
  have := sign_mul_self (tailReverse (r := r) (m : ℕ))
  rw [h, zero_mul] at this
  exact zero_ne_one this

theorem cellCoord_jacquetPoint (x : InversionRoot (Fin.revPerm : Equiv.Perm (Fin r)) → ℂ) :
    cellCoord (jacquetPoint x : Matrix (Fin r) (Fin r) ℂ) = x := by
  funext p
  obtain ⟨⟨a, b⟩, hab⟩ := p
  have hlt : a < b := (isInversionRoot_revPerm a b).mp hab
  have hm : r - 1 - (a : ℕ) < r := by have := a.isLt; omega
  have hc : ∀ i j : {j : Fin r // r - 1 - (a : ℕ) ≤ (j : ℕ)}, j < i →
      (coordCols a b j : ℕ) < (i : ℕ) - (r - 1 - (a : ℕ)) := by
    intro i j hji
    have hji' : (j : ℕ) < (i : ℕ) := hji
    have := i.1.isLt
    have := j.2
    have hj : (j : ℕ) - (r - 1 - (a : ℕ)) < (a : ℕ) := by omega
    simp only [coordCols, hj, dite_true]
    omega
  simp only [cellCoord]
  rw [tailMinorWith_jacquetPoint x _ _ hc, tailMinor_jacquetPoint, mul_div_cancel_left₀ _
    (fun h => zero_ne_one (by
      have := sign_mul_self (tailReverse (r := r) (r - 1 - (a : ℕ)))
      rwa [h, zero_mul] at this))]
  let i₀ : {j : Fin r // r - 1 - (a : ℕ) ≤ (j : ℕ)} := ⟨⟨r - 1, by omega⟩, by simp⟩
  rw [Finset.prod_eq_single i₀]
  · have h₀ : ¬ ((i₀ : ℕ) - (r - 1 - (a : ℕ)) < (a : ℕ)) := by
      simp only [i₀]
      omega
    have hlow : tailLow (r - 1 - (a : ℕ)) i₀ = a := by
      apply Fin.ext
      simp only [tailLow, i₀]
      have := a.isLt
      omega
    simp only [coordCols, h₀, ↓reduceDIte, hlow, unipotentEntry, hlt]
  · intro i _ hi
    have hi' : (i : ℕ) - (r - 1 - (a : ℕ)) < (a : ℕ) := by
      have := i.1.isLt
      have : (i : ℕ) ≠ r - 1 := fun h => hi (Subtype.ext (Fin.ext h))
      omega
    have hlow : coordCols a b i = tailLow (r - 1 - (a : ℕ)) i := by
      simp only [coordCols, hi', dite_true]
      rfl
    rw [hlow, unipotentEntry_self]
  · intro h
    exact absurd (Finset.mem_univ i₀) h

/-! ## The Jacquet integrand of the family -/

/-- The character factor `ē(∑ᵢ x_{i,i+1})` of the Jacquet integrand. -/
def jacquetCharacter (x : InversionRoot (Fin.revPerm : Equiv.Perm (Fin r)) → ℂ) : ℂ :=
  conj ((Langlands.LocalFactor.Archimedean.complexStandardCharacter
      (∑ p : InversionRoot (Fin.revPerm : Equiv.Perm (Fin r)),
        if (p.1.2 : ℕ) = p.1.1 + 1 then x p else 0) : Circle) : ℂ)

theorem jacquetIntegrand_eq (f : Langlands.GeneralLinear r ℂ → ℂ)
    (x : InversionRoot (Fin.revPerm : Equiv.Perm (Fin r)) → ℂ) :
    kpComplexCoordinateJacquetIntegrand f x = jacquetCharacter x * f (jacquetPoint x) :=
  rfl

theorem jacquetCharacter_zero :
    jacquetCharacter (0 : InversionRoot (Fin.revPerm : Equiv.Perm (Fin r)) → ℂ) = 1 := by
  simp [jacquetCharacter]

theorem continuous_jacquetCharacter : Continuous (jacquetCharacter (r := r)) := by
  unfold jacquetCharacter
  refine Complex.continuous_conj.comp (continuous_subtype_val.comp
    (Langlands.LocalFactor.Archimedean.complexStandardCharacter.continuous_toFun.comp ?_))
  refine continuous_finsetSum _ fun p _ => ?_
  exact continuous_if_const _ (fun _ => continuous_apply p) (fun _ => continuous_const)

/-- The factor multiplying `φ(x)` in the Jacquet integrand of `openCellSection k ε φ s`:
`ē(n(x)) · ∏_m smoothTransition(cellRatio m - ε_m) · covariantFactor k s` at `w₀⁻¹ n(x)`. -/
def jacquetWeight (k : Fin r → ℤ) (ε : Fin r → ℝ) (s : Fin r → ℂ)
    (x : InversionRoot (Fin.revPerm : Equiv.Perm (Fin r)) → ℂ) : ℂ :=
  jacquetCharacter x *
    (((∏ m : Fin r, Real.smoothTransition
        (cellRatio m (jacquetPoint x : Matrix (Fin r) (Fin r) ℂ) - ε m) : ℝ) : ℂ) *
      covariantFactor k s (jacquetPoint x : Matrix (Fin r) (Fin r) ℂ))

theorem jacquetIntegrand_openCellSection (k : Fin r → ℤ) (ε : Fin r → ℝ)
    (φ : (InversionRoot (Fin.revPerm : Equiv.Perm (Fin r)) → ℂ) → ℝ) (s : Fin r → ℂ)
    (x : InversionRoot (Fin.revPerm : Equiv.Perm (Fin r)) → ℂ) :
    kpComplexCoordinateJacquetIntegrand (openCellSection k ε φ s) x =
      ((φ x : ℝ) : ℂ) * jacquetWeight k ε s x := by
  rw [jacquetIntegrand_eq, openCellSection, sectionMatrix]
  simp only [isCell_jacquetPoint, ↓reduceIte, cutoff, cellCoord_jacquetPoint, jacquetWeight]
  push_cast
  ring

theorem continuous_comp_jacquetPoint {β : Type*} [TopologicalSpace β]
    {h : Matrix (Fin r) (Fin r) ℂ → β}
    (hh : ∀ x : InversionRoot (Fin.revPerm : Equiv.Perm (Fin r)) → ℂ,
      ContinuousAt h (jacquetPoint x : Matrix (Fin r) (Fin r) ℂ)) :
    Continuous fun x : InversionRoot (Fin.revPerm : Equiv.Perm (Fin r)) → ℂ =>
      h (jacquetPoint x : Matrix (Fin r) (Fin r) ℂ) :=
  continuous_iff_continuousAt.2 fun x =>
    ContinuousAt.comp (f := fun x : InversionRoot (Fin.revPerm : Equiv.Perm (Fin r)) → ℂ =>
      ((jacquetPoint x : Langlands.GeneralLinear r ℂ) : Matrix (Fin r) (Fin r) ℂ)) (hh x)
      continuous_jacquetPoint.continuousAt

theorem continuous_cellRatio_jacquetPoint (m : ℕ) :
    Continuous fun x : InversionRoot (Fin.revPerm : Equiv.Perm (Fin r)) → ℂ =>
      cellRatio m (jacquetPoint x : Matrix (Fin r) (Fin r) ℂ) :=
  continuous_comp_jacquetPoint fun x => (contDiffAt_cellRatio m (jacquetPoint x)).continuousAt

theorem continuous_jacquetWeight (k : Fin r → ℤ) (ε : Fin r → ℝ) :
    Continuous fun q : (Fin r → ℂ) × (InversionRoot (Fin.revPerm : Equiv.Perm (Fin r)) → ℂ) =>
      jacquetWeight k ε q.1 q.2 := by
  unfold jacquetWeight covariantFactor
  refine (continuous_jacquetCharacter.comp continuous_snd).mul
    ((Complex.continuous_ofReal.comp ?_).mul ?_)
  · exact continuous_finsetProd _ fun m _ => Real.smoothTransition.continuous.comp
      (((continuous_cellRatio_jacquetPoint m).comp continuous_snd).sub continuous_const)
  · refine continuous_finsetProd _ fun i _ => Continuous.mul ?_ ?_
    · exact (continuous_comp_jacquetPoint fun x =>
        (contDiffAt_phase_rowRatio_zpow (k i) i (isCell_jacquetPoint x)).continuousAt).comp
          continuous_snd
    · refine Continuous.cpow ?_ (((continuous_apply i).comp continuous_fst).add continuous_const)
        fun q => Complex.ofReal_mem_slitPlane.2 (gramRatio_pos i (jacquetPoint q.2))
      exact Complex.continuous_ofReal.comp ((continuous_comp_jacquetPoint fun x =>
        (contDiffAt_gramRatio i (jacquetPoint x)).continuousAt).comp continuous_snd)

theorem continuous_jacquetWeight_right (k : Fin r → ℤ) (ε : Fin r → ℝ) (s : Fin r → ℂ) :
    Continuous fun x : InversionRoot (Fin.revPerm : Equiv.Perm (Fin r)) → ℂ =>
      jacquetWeight k ε s x := by
  have h := (continuous_jacquetWeight (r := r) k ε).comp
    (continuous_const.prodMk continuous_id :
      Continuous fun x : InversionRoot (Fin.revPerm : Equiv.Perm (Fin r)) → ℂ => (s, x))
  exact h

theorem differentiable_jacquetWeight (k : Fin r → ℤ) (ε : Fin r → ℝ)
    (x : InversionRoot (Fin.revPerm : Equiv.Perm (Fin r)) → ℂ) :
    Differentiable ℂ fun s => jacquetWeight k ε s x := by
  have hd : ∀ i : Fin r, Differentiable ℂ fun s : Fin r → ℂ =>
      phase (rowRatio i (jacquetPoint x : Matrix (Fin r) (Fin r) ℂ)) ^ k i *
        ((gramRatio i (jacquetPoint x : Matrix (Fin r) (Fin r) ℂ) : ℝ) : ℂ) ^
          (s i + rhoShift r i) := by
    intro i
    refine Differentiable.const_mul ?_ _
    intro s
    refine DifferentiableAt.const_cpow ?_ (Or.inl ?_)
    · fun_prop
    · exact Complex.ofReal_ne_zero.mpr (gramRatio_pos i (jacquetPoint x)).ne'
  unfold jacquetWeight covariantFactor
  refine Differentiable.const_mul (Differentiable.const_mul ?_ _) _
  intro s
  exact (HasFDerivAt.finsetProd fun i _ => (hd i s).hasFDerivAt).differentiableAt

/-! ## The Jacquet integral of the family -/

instance isAddHaarMeasure_kpComplexCoordinateMeasure (ι : Type) [Fintype ι] :
    (kpComplexCoordinateMeasure ι).IsAddHaarMeasure := by
  unfold kpComplexCoordinateMeasure
  infer_instance

/-- For a bump function `f`, the Jacquet integral of `openCellSection k ε f s` converges and is an
entire function of `s`: the integrand is `f(x)` times a weight continuous in `(s, x)` and
holomorphic in `s`. -/
theorem jacquetIntegral_openCellSection (k : Fin r → ℤ) (ε : Fin r → ℝ)
    (f : ContDiffBump (0 : InversionRoot (Fin.revPerm : Equiv.Perm (Fin r)) → ℂ)) :
    (∀ s, MeasureTheory.Integrable (kpComplexCoordinateJacquetIntegrand (openCellSection k ε f s))
        (kpComplexCoordinateMeasure (InversionRoot (Fin.revPerm : Equiv.Perm (Fin r))))) ∧
      Differentiable ℂ fun s => kpComplexCoordinateJacquetIntegral (openCellSection k ε f s) := by
  have hW := continuous_jacquetWeight (r := r) k ε
  have hF : ∀ s x, kpComplexCoordinateJacquetIntegrand (openCellSection k ε f s) x =
      ((f x : ℝ) : ℂ) * jacquetWeight k ε s x :=
    fun s x => jacquetIntegrand_openCellSection k ε f s x
  have h := Langlands.Analysis.dominatedHolomorphicIntegral (E := Fin r → ℂ)
    (α := InversionRoot (Fin.revPerm : Equiv.Perm (Fin r)) → ℂ)
    (kpComplexCoordinateMeasure (InversionRoot (Fin.revPerm : Equiv.Perm (Fin r)))) Set.univ
    (fun s x => kpComplexCoordinateJacquetIntegrand (openCellSection k ε f s) x) ?_ ?_ ?_
  · exact ⟨fun s => h.1 s (Set.mem_univ s), differentiableOn_univ.mp h.2⟩
  · intro s
    simp only [hF]
    exact (Continuous.mul (Complex.continuous_ofReal.comp f.continuous)
      (continuous_jacquetWeight_right k ε s)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun x => ?_
    simp only [hF]
    exact ((differentiable_jacquetWeight k ε x).const_mul _).differentiableOn
  · intro p _
    obtain ⟨C, hC⟩ := ((isCompact_closedBall p 2).prod
      (isCompact_closedBall (0 : InversionRoot (Fin.revPerm : Equiv.Perm (Fin r)) → ℂ)
        f.rOut)).exists_bound_of_continuousOn hW.continuousOn
    refine ⟨1, one_pos, Set.subset_univ _, fun x => C * f x, f.integrable.const_mul C,
      Filter.Eventually.of_forall fun x q hq => ?_⟩
    rw [hF, norm_mul, Complex.norm_real, Real.norm_of_nonneg f.nonneg, mul_comm]
    by_cases hx : f x = 0
    · simp [hx]
    · have hxs : x ∈ Metric.closedBall (0 : InversionRoot (Fin.revPerm : Equiv.Perm (Fin r)) → ℂ)
          f.rOut := by
        have : x ∈ Function.support f := hx
        rw [f.support_eq] at this
        exact Metric.ball_subset_closedBall this
      have hq' : q ∈ Metric.closedBall p 2 :=
        Metric.ball_subset_closedBall (by rwa [mul_one] at hq)
      exact mul_le_mul_of_nonneg_right (hC (q, x) ⟨hq', hxs⟩) f.nonneg

theorem half_sq_le_re_conj_mul {a w : ℂ} (h : ‖w - a‖ < ‖a‖ / 2) :
    ‖a‖ ^ 2 / 2 ≤ (conj a * w).re := by
  have h1 : conj a * w = ((‖a‖ ^ 2 : ℝ) : ℂ) + conj a * (w - a) := by
    rw [mul_sub, Complex.conj_mul']
    push_cast
    ring
  rw [h1, Complex.add_re, Complex.ofReal_re]
  have h2 := (abs_le.mp (Complex.abs_re_le_norm (conj a * (w - a)))).1
  rw [norm_mul, Complex.norm_conj] at h2
  have h3 : ‖a‖ * ‖w - a‖ ≤ ‖a‖ * (‖a‖ / 2) := mul_le_mul_of_nonneg_left h.le (norm_nonneg a)
  have h4 : ‖a‖ * (‖a‖ / 2) = ‖a‖ ^ 2 / 2 := by ring
  linarith

/-- The weight does not vanish at `x = 0` when the cutoffs `ε` lie below the values of the
`cellRatio` at `w₀⁻¹ = w₀⁻¹ n(0)`. -/
theorem jacquetWeight_zero_ne_zero (k : Fin r → ℤ) {ε : Fin r → ℝ} (s : Fin r → ℂ)
    (hε : ∀ m : Fin r, ε m < cellRatio m (jacquetPoint (0 : InversionRoot (Fin.revPerm : Equiv.Perm (Fin r)) → ℂ) : Matrix (Fin r) (Fin r) ℂ)) :
    jacquetWeight k ε s 0 ≠ 0 := by
  rw [jacquetWeight, jacquetCharacter_zero, one_mul]
  refine mul_ne_zero ?_ ?_
  · refine Complex.ofReal_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun m _ => ?_)
    exact (Real.smoothTransition.pos_of_pos (sub_pos.mpr (hε m))).ne'
  · refine Finset.prod_ne_zero_iff.mpr fun i _ => mul_ne_zero ?_ ?_
    · exact zpow_ne_zero _ (phase_ne_zero (rowRatio_ne_zero (isCell_jacquetPoint _) i))
    · intro h
      rw [Complex.cpow_eq_zero_iff] at h
      exact (Complex.ofReal_ne_zero.mpr (gramRatio_pos i (jacquetPoint 0)).ne') h.1

theorem cellRatio_jacquetPoint_pos (x : InversionRoot (Fin.revPerm : Equiv.Perm (Fin r)) → ℂ)
    (m : ℕ) : 0 < cellRatio m (jacquetPoint x : Matrix (Fin r) (Fin r) ℂ) :=
  div_pos (pow_pos (norm_pos_iff.mpr (tailMinor_ne_zero (isCell_jacquetPoint x) m)) 2)
    (gramMinor_pos _ _)

/-- If the weight stays within half its (nonzero) value at `0` on the support of the bump
function `f`, the Jacquet integral of `openCellSection k ε f s` does not vanish. -/
theorem jacquetIntegral_ne_zero_of_near (k : Fin r → ℤ) (ε : Fin r → ℝ) (s : Fin r → ℂ)
    (f : ContDiffBump (0 : InversionRoot (Fin.revPerm : Equiv.Perm (Fin r)) → ℂ))
    (hnear : ∀ x ∈ Metric.ball (0 : InversionRoot (Fin.revPerm : Equiv.Perm (Fin r)) → ℂ) f.rOut,
      ‖jacquetWeight k ε s x - jacquetWeight k ε s 0‖ < ‖jacquetWeight k ε s 0‖ / 2) :
    kpComplexCoordinateJacquetIntegral (openCellSection k ε f s) ≠ 0 := by
  intro h0
  have hint := (jacquetIntegral_openCellSection k ε f).1 s
  set μ := kpComplexCoordinateMeasure (InversionRoot (Fin.revPerm : Equiv.Perm (Fin r)))
  set a := jacquetWeight k ε s 0
  have hint' : MeasureTheory.Integrable (fun x => conj a *
      kpComplexCoordinateJacquetIntegrand (openCellSection k ε f s) x) μ := hint.const_mul _
  have hre : ∫ x, (conj a * kpComplexCoordinateJacquetIntegrand (openCellSection k ε f s) x).re
      ∂μ = 0 := by
    have h1 := integral_re hint'
    simp only [RCLike.re_to_complex] at h1
    rw [h1, MeasureTheory.integral_const_mul]
    unfold kpComplexCoordinateJacquetIntegral at h0
    rw [h0, mul_zero, Complex.zero_re]
  have hle : ∫ x, f x * (‖a‖ ^ 2 / 2) ∂μ ≤
      ∫ x, (conj a * kpComplexCoordinateJacquetIntegrand (openCellSection k ε f s) x).re ∂μ := by
    refine MeasureTheory.integral_mono (f.integrable.mul_const _) ?_ fun x => ?_
    · simpa only [RCLike.re_to_complex] using hint'.re
    · simp only
      rw [jacquetIntegrand_openCellSection, mul_left_comm, Complex.re_ofReal_mul]
      by_cases hx : f x = 0
      · rw [hx, zero_mul, zero_mul]
      · have hxb : x ∈ Metric.ball (0 : InversionRoot (Fin.revPerm : Equiv.Perm (Fin r)) → ℂ)
            f.rOut := by
          have : x ∈ Function.support f := hx
          rwa [f.support_eq] at this
        exact mul_le_mul_of_nonneg_left (half_sq_le_re_conj_mul (hnear x hxb)) f.nonneg
  have hpos : 0 < ∫ x, f x * (‖a‖ ^ 2 / 2) ∂μ := by
    rw [MeasureTheory.integral_mul_const]
    have h00 := hnear 0 (Metric.mem_ball_self f.rOut_pos)
    rw [sub_self, norm_zero] at h00
    exact mul_pos f.integral_pos (div_pos (pow_pos (by linarith) 2) two_pos)
  linarith

/-- For every `s₀` there is a member of the open-cell family whose Jacquet integral is entire and
does not vanish at `s₀`: the cutoffs `ε` keep the point `w₀⁻¹ n(0)`, and the bump function `φ` is
concentrated so near `x = 0` that the weight stays close to its nonzero value at `0`. -/
theorem exists_jacquetIntegral_ne_zero (k : Fin r → ℤ) (s₀ : Fin r → ℂ) :
    ∃ (ε : Fin r → ℝ) (φ : (InversionRoot (Fin.revPerm : Equiv.Perm (Fin r)) → ℂ) → ℝ),
      (∀ m, 0 < ε m) ∧ ContDiff ℝ ∞ φ ∧
        Differentiable ℂ (fun s => kpComplexCoordinateJacquetIntegral (openCellSection k ε φ s)) ∧
          kpComplexCoordinateJacquetIntegral (openCellSection k ε φ s₀) ≠ 0 := by
  obtain ⟨ε, hε, hεlt⟩ : ∃ ε : Fin r → ℝ, (∀ m, 0 < ε m) ∧
      ∀ m : Fin r, ε m < cellRatio m (jacquetPoint (0 : InversionRoot (Fin.revPerm : Equiv.Perm (Fin r)) → ℂ) : Matrix (Fin r) (Fin r) ℂ) :=
    ⟨fun m => cellRatio m (jacquetPoint (0 : InversionRoot (Fin.revPerm : Equiv.Perm (Fin r)) → ℂ) : Matrix (Fin r) (Fin r) ℂ) / 2,
      fun m => half_pos (cellRatio_jacquetPoint_pos 0 m),
      fun m => half_lt_self (cellRatio_jacquetPoint_pos 0 m)⟩
  have ha := jacquetWeight_zero_ne_zero k s₀ hεlt
  have hWc := continuous_jacquetWeight_right k ε s₀
  obtain ⟨δ, hδ, hδW⟩ := Metric.continuousAt_iff.mp (hWc.continuousAt (x := (0 : InversionRoot (Fin.revPerm : Equiv.Perm (Fin r)) → ℂ)))
    (‖jacquetWeight k ε s₀ 0‖ / 2) (half_pos (norm_pos_iff.mpr ha))
  obtain ⟨f, hf⟩ : ∃ f : ContDiffBump (0 : InversionRoot (Fin.revPerm : Equiv.Perm (Fin r)) → ℂ), f.rOut = δ :=
    ⟨⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩, rfl⟩
  refine ⟨ε, f, hε, f.contDiff, (jacquetIntegral_openCellSection k ε f).2,
    jacquetIntegral_ne_zero_of_near k ε s₀ f fun x hx => ?_⟩
  rw [hf] at hx
  have hd := hδW (Metric.mem_ball.mp hx)
  rwa [dist_eq_norm] at hd

end Langlands.KazhdanPatterson.KPComplexOpenCell
