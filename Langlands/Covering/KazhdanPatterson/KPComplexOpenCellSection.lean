import Langlands.Covering.KazhdanPatterson.KPComplexJacquetFunctionalEquationStatement
import Langlands.Representation.Archimedean.ComplexDuality.GramWeight
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# A flat family of `GL_r(ℂ)` supported in the open Bruhat cell

For `k ∈ ℤ^r`, thresholds `ε : Fin r → ℝ` and a smooth function `φ` of the coordinates of the
upper unipotent group `N`, this module constructs a flat family `s ↦ openCellSection k ε φ s` of
the principal series of `GL_r(ℂ)` in the conventions of
`Langlands.Covering.KazhdanPatterson.KPComplexJacquetFunctionalEquationStatement`. The module
`Langlands.Covering.KazhdanPatterson.KPComplexOpenCellJacquet` evaluates the family at the points
`w₀⁻¹ n` of the Jacquet integral.

The construction uses no decomposition of the group. For a complex `r × r` matrix `y` and
`m < r`:

* `tailMinor m y` is the minor of the rows `m, …, r-1` in the first `r - m` columns. Left
  multiplication by an upper triangular matrix `b` multiplies it by `∏_{j ≥ m} b_{jj}`
  (`tailMinorWith_upper_mul`). (Right multiplication by an upper unipotent matrix `n` does not
  change it either, since the first `r - m` columns of `y n` are those of `y` times the leading
  block of `n`, of determinant `1`; this module neither uses nor proves that fact.)
* `gramMinor m y` (from `Langlands.Archimedean.ComplexDuality`) is the Gram determinant of the rows
  `m, …, r-1`. Left multiplication by `b` multiplies it by `∏_{j ≥ m} |b_{jj}|²`, and it is `1` on
  `U(r)`.
* `cellCoord y` collects the ratios of minors that are the coordinates of `n` when
  `y = b w₀⁻¹ n` (Cramer's rule); they are invariant under left multiplication by `b`.

The open cell is the set `IsCell` of the matrices all of whose minors `tailMinor m y` are nonzero.
On it the family is

`F_s(y) = cutoff(y) · ∏ᵢ (Qᵢ(y)/|Qᵢ(y)|)^{kᵢ} · Hᵢ(y)^{sᵢ + (r-1)/2 - i}`,

with `Qᵢ = tailMinor i / tailMinor (i+1)`, `Hᵢ = gramMinor i / gramMinor (i+1)` and
`cutoff(y) = ∏_m smoothTransition(|tailMinor m y|² / gramMinor m y - ε_m) · φ(cellCoord y)`; off the
open cell it is `0`. At each invertible matrix outside the open cell at least one of the
left-invariant ratios `|tailMinor m y|² / gramMinor m y` vanishes; by continuity it stays below its
positive threshold `ε_m` on a neighbourhood, where the factor
`smoothTransition(|tailMinor m y|² / gramMinor m y - ε_m)` and hence the cutoff are `0`. So `F_s`
vanishes near every invertible matrix outside the open cell, and it is smooth.
-/

noncomputable section

open Matrix Filter Topology
open scoped Manifold ContDiff ComplexConjugate Matrix.Norms.Operator

set_option autoImplicit false

namespace Langlands.KazhdanPatterson.KPComplexOpenCell

open Langlands.Archimedean Langlands.Archimedean.ComplexDuality Langlands.GeneralLinear

-- As in `Langlands.Representation.Archimedean.ComplexDuality.GramWeight`: the charts on units need
-- reduction through the normed-ring instances of matrices.
set_option backward.isDefEq.respectTransparency false

variable {r : ℕ}

/-! ## Minors of the lower rows -/

/-- The first columns `0, …, r - 1 - m`, indexed by the rows `m, …, r - 1`. -/
def firstCols (m : ℕ) : {j : Fin r // m ≤ (j : ℕ)} → Fin r :=
  fun j => ⟨(j : ℕ) - m, lt_of_le_of_lt (Nat.sub_le _ _) j.1.isLt⟩

/-- The minor of the rows `m, …, r - 1` of `y` in the columns `c`. -/
def tailMinorWith (m : ℕ) (c : {j : Fin r // m ≤ (j : ℕ)} → Fin r)
    (y : Matrix (Fin r) (Fin r) ℂ) : ℂ :=
  ((tailRows m y).submatrix id c).det

/-- The minor of the rows `m, …, r - 1` of `y` in its first `r - m` columns. -/
def tailMinor (m : ℕ) (y : Matrix (Fin r) (Fin r) ℂ) : ℂ :=
  tailMinorWith m (firstCols m) y

theorem contDiff_entry (i j : Fin r) :
    ContDiff ℝ ∞ (fun y : Matrix (Fin r) (Fin r) ℂ => y i j) := by
  let e : Matrix (Fin r) (Fin r) ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun y => y i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact (LinearMap.toContinuousLinearMap e).contDiff

theorem contDiff_tailMinorWith (m : ℕ) (c : {j : Fin r // m ≤ (j : ℕ)} → Fin r) :
    ContDiff ℝ ∞ (tailMinorWith (r := r) m c) := by
  unfold tailMinorWith
  simp_rw [Matrix.det_apply']
  exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ =>
    contDiff_entry ((σ i : {j : Fin r // m ≤ (j : ℕ)}) : Fin r) (c i))

theorem tailMinorWith_upper_mul (m : ℕ) (c : {j : Fin r // m ≤ (j : ℕ)} → Fin r)
    {b : Matrix (Fin r) (Fin r) ℂ} (hb : b.IsUpperTriangular) (y : Matrix (Fin r) (Fin r) ℂ) :
    tailMinorWith m c (b * y) =
      (∏ i : {j : Fin r // m ≤ (j : ℕ)}, b i i) * tailMinorWith m c y := by
  have h : (tailRows m (b * y)).submatrix id c =
      b.submatrix (Subtype.val : {j : Fin r // m ≤ (j : ℕ)} → Fin r) Subtype.val *
        (tailRows m y).submatrix id c := by
    rw [tailRows_upper_mul m hb]
    ext i j
    simp [Matrix.mul_apply]
  rw [tailMinorWith, h, Matrix.det_mul, det_submatrix_tail hb, tailMinorWith]

theorem tailMinorWith_borel_mul (m : ℕ) (c : {j : Fin r // m ≤ (j : ℕ)} → Fin r)
    (a : Fin r → ℂˣ) (u : upperUnipotent r ℂ) (y : Matrix (Fin r) (Fin r) ℂ) :
    tailMinorWith m c ((((Iwasawa.diagonalUnits a : Langlands.GeneralLinear r ℂ) *
        (u : Langlands.GeneralLinear r ℂ) : Langlands.GeneralLinear r ℂ) :
          Matrix (Fin r) (Fin r) ℂ) * y) =
      (∏ i : {j : Fin r // m ≤ (j : ℕ)}, (a i : ℂ)) * tailMinorWith m c y := by
  have hb : (Matrix.diagonal (fun i => (a i : ℂ)) *
      ((u : Langlands.GeneralLinear r ℂ) : Matrix (Fin r) (Fin r) ℂ)).IsUpperTriangular :=
    (Matrix.blockTriangular_diagonal _).mul u.2.1
  rw [val_diagonalUnits_mul, tailMinorWith_upper_mul m c hb]
  congr 2
  funext i
  rw [Matrix.diagonal_mul, u.2.2 i, mul_one]

theorem tailMinorWith_of_le (m : ℕ) (hm : r ≤ m) (c : {j : Fin r // m ≤ (j : ℕ)} → Fin r)
    (y : Matrix (Fin r) (Fin r) ℂ) : tailMinorWith m c y = 1 := by
  have : IsEmpty {j : Fin r // m ≤ (j : ℕ)} :=
    ⟨fun j => absurd j.2 (by have := j.1.isLt; omega)⟩
  exact Matrix.det_isEmpty

/-- The product over the rows `j ≥ m` splits off the row `m`. -/
theorem prod_tail_succ' {M : Type*} [CommMonoid M] (m : Fin r) (c : Fin r → M) :
    ∏ i : {j : Fin r // (m : ℕ) ≤ (j : ℕ)}, c i =
      c m * ∏ i : {j : Fin r // (m : ℕ) + 1 ≤ (j : ℕ)}, c i := by
  rw [← Finset.prod_subtype (Finset.univ.filter fun j : Fin r => (m : ℕ) ≤ (j : ℕ))
      (by simp) c,
    ← Finset.prod_subtype (Finset.univ.filter fun j : Fin r => (m : ℕ) + 1 ≤ (j : ℕ))
      (by simp) c]
  have : Finset.univ.filter (fun j : Fin r => (m : ℕ) ≤ (j : ℕ)) =
      insert m (Finset.univ.filter fun j : Fin r => (m : ℕ) + 1 ≤ (j : ℕ)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [this, Finset.prod_insert (by simp)]

/-! ## The open cell -/

/-- The open Bruhat cell `B w₀⁻¹ N`: all the minors `tailMinor m y`, `m < r`, are nonzero. -/
def IsCell (y : Matrix (Fin r) (Fin r) ℂ) : Prop :=
  ∀ m : Fin r, tailMinor (m : ℕ) y ≠ 0

theorem tailMinor_ne_zero {y : Matrix (Fin r) (Fin r) ℂ} (hy : IsCell y) (m : ℕ) :
    tailMinor m y ≠ 0 := by
  by_cases hm : m < r
  · exact hy ⟨m, hm⟩
  · rw [tailMinor, tailMinorWith_of_le m (not_lt.mp hm)]
    exact one_ne_zero

theorem isOpen_isCell : IsOpen {y : Matrix (Fin r) (Fin r) ℂ | IsCell y} := by
  have : {y : Matrix (Fin r) (Fin r) ℂ | IsCell y} =
      ⋂ m : Fin r, (tailMinor (m : ℕ)) ⁻¹' {0}ᶜ := by
    ext y
    simp [IsCell]
  rw [this]
  exact isOpen_iInter_of_finite fun m =>
    (contDiff_tailMinorWith (r := r) _ _).continuous.isOpen_preimage _ isOpen_compl_singleton

theorem prod_tail_ne_zero (m : ℕ) (a : Fin r → ℂˣ) :
    ∏ i : {j : Fin r // m ≤ (j : ℕ)}, (a i : ℂ) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => (a i).ne_zero

theorem isCell_borel_mul_iff (a : Fin r → ℂˣ) (u : upperUnipotent r ℂ)
    (y : Matrix (Fin r) (Fin r) ℂ) :
    IsCell ((((Iwasawa.diagonalUnits a : Langlands.GeneralLinear r ℂ) *
        (u : Langlands.GeneralLinear r ℂ) : Langlands.GeneralLinear r ℂ) :
          Matrix (Fin r) (Fin r) ℂ) * y) ↔ IsCell y := by
  simp only [IsCell, tailMinor, tailMinorWith_borel_mul, ne_eq, mul_eq_zero,
    prod_tail_ne_zero, false_or]

/-! ## Gram determinants -/

theorem contDiff_gramMinor (m : ℕ) :
    ContDiff ℝ ∞ (gramMinor m : Matrix (Fin r) (Fin r) ℂ → ℝ) :=
  Complex.reCLM.contDiff.comp (contDiff_tailGram m)

theorem gramMinor_unitary (m : ℕ) {κ : Langlands.GeneralLinear r ℂ}
    (hκ : κ ∈ unitaryCompact ℂ r) : gramMinor m (κ : Matrix (Fin r) (Fin r) ℂ) = 1 := by
  have h := tailGram_mul_unitary m (1 : Matrix (Fin r) (Fin r) ℂ) hκ
  rw [Matrix.one_mul, tailGram_one] at h
  rw [gramMinor, h, Complex.one_re]

/-! ## Coordinates of the unipotent part -/

/-- For `a < b`, the columns `0, …, a-1` and `b`, indexed by the rows `r - 1 - a, …, r - 1`. -/
def coordCols (a b : Fin r) : {j : Fin r // r - 1 - (a : ℕ) ≤ (j : ℕ)} → Fin r :=
  fun j => if h : (j : ℕ) - (r - 1 - (a : ℕ)) < (a : ℕ) then
      ⟨(j : ℕ) - (r - 1 - (a : ℕ)), lt_trans h a.isLt⟩
    else b

/-- The coordinates of the unipotent part `n` of `y = b w₀⁻¹ n` (Cramer's rule): the entry
`(a, b)` is the minor of the rows `r-1-a, …, r-1` in the columns `0, …, a-1, b`, divided by the
minor of the same rows in the columns `0, …, a`. -/
def cellCoord (y : Matrix (Fin r) (Fin r) ℂ) :
    InversionRoot (Fin.revPerm : Equiv.Perm (Fin r)) → ℂ :=
  fun p => tailMinorWith (r - 1 - (p.1.1 : ℕ)) (coordCols p.1.1 p.1.2) y /
    tailMinor (r - 1 - (p.1.1 : ℕ)) y

theorem cellCoord_borel_mul (a : Fin r → ℂˣ) (u : upperUnipotent r ℂ)
    (y : Matrix (Fin r) (Fin r) ℂ) :
    cellCoord ((((Iwasawa.diagonalUnits a : Langlands.GeneralLinear r ℂ) *
        (u : Langlands.GeneralLinear r ℂ) : Langlands.GeneralLinear r ℂ) :
          Matrix (Fin r) (Fin r) ℂ) * y) = cellCoord y := by
  funext p
  simp only [cellCoord, tailMinor, tailMinorWith_borel_mul]
  exact mul_div_mul_left _ _ (prod_tail_ne_zero _ a)

/-! ## Ratios -/

/-- The ratio `Qᵢ = tailMinor i / tailMinor (i+1)`, which transforms by the entry `bᵢᵢ`. -/
def rowRatio (i : ℕ) (y : Matrix (Fin r) (Fin r) ℂ) : ℂ :=
  tailMinor i y / tailMinor (i + 1) y

/-- The ratio `Hᵢ = gramMinor i / gramMinor (i+1)`, which transforms by `|bᵢᵢ|²` and is `1` on
`U(r)`. -/
def gramRatio (i : ℕ) (y : Matrix (Fin r) (Fin r) ℂ) : ℝ :=
  gramMinor i y / gramMinor (i + 1) y

/-- The left-invariant ratio `|tailMinor m y|² / gramMinor m y`. On invertible matrices, where
`gramMinor m y > 0`, it vanishes exactly when `tailMinor m y = 0`; outside the open cell this
happens for at least one `m`. -/
def cellRatio (m : ℕ) (y : Matrix (Fin r) (Fin r) ℂ) : ℝ :=
  ‖tailMinor m y‖ ^ 2 / gramMinor m y

theorem rowRatio_borel_mul (a : Fin r → ℂˣ) (u : upperUnipotent r ℂ) (i : Fin r)
    (y : Matrix (Fin r) (Fin r) ℂ) :
    rowRatio i ((((Iwasawa.diagonalUnits a : Langlands.GeneralLinear r ℂ) *
        (u : Langlands.GeneralLinear r ℂ) : Langlands.GeneralLinear r ℂ) :
          Matrix (Fin r) (Fin r) ℂ) * y) = (a i : ℂ) * rowRatio i y := by
  simp only [rowRatio, tailMinor, tailMinorWith_borel_mul]
  rw [prod_tail_succ' i (fun j => (a j : ℂ)), mul_assoc, mul_div_assoc,
    mul_div_mul_left _ _ (prod_tail_ne_zero _ a)]

theorem gramRatio_borel_mul (a : Fin r → ℂˣ) (u : upperUnipotent r ℂ) (i : Fin r)
    (y : Matrix (Fin r) (Fin r) ℂ) :
    gramRatio i ((((Iwasawa.diagonalUnits a : Langlands.GeneralLinear r ℂ) *
        (u : Langlands.GeneralLinear r ℂ) : Langlands.GeneralLinear r ℂ) :
          Matrix (Fin r) (Fin r) ℂ) * y) = Complex.normSq (a i : ℂ) * gramRatio i y := by
  have hP : ∏ j : {j : Fin r // (i : ℕ) + 1 ≤ (j : ℕ)}, Complex.normSq (a j : ℂ) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => (Complex.normSq_pos.mpr (a j).ne_zero).ne'
  simp only [gramRatio, gramMinor_borel_mul]
  rw [prod_tail_succ' i (fun j => Complex.normSq (a j : ℂ)), mul_assoc, mul_div_assoc,
    mul_div_mul_left _ _ hP]

theorem cellRatio_borel_mul (a : Fin r → ℂˣ) (u : upperUnipotent r ℂ) (m : ℕ)
    (y : Matrix (Fin r) (Fin r) ℂ) :
    cellRatio m ((((Iwasawa.diagonalUnits a : Langlands.GeneralLinear r ℂ) *
        (u : Langlands.GeneralLinear r ℂ) : Langlands.GeneralLinear r ℂ) :
          Matrix (Fin r) (Fin r) ℂ) * y) = cellRatio m y := by
  have hP : ∏ j : {j : Fin r // m ≤ (j : ℕ)}, Complex.normSq (a j : ℂ) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => (Complex.normSq_pos.mpr (a j).ne_zero).ne'
  have hnorm : ‖∏ j : {j : Fin r // m ≤ (j : ℕ)}, (a j : ℂ)‖ ^ 2 =
      ∏ j : {j : Fin r // m ≤ (j : ℕ)}, Complex.normSq (a j : ℂ) := by
    rw [norm_prod, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun j _ => (Complex.normSq_eq_norm_sq _).symm
  simp only [cellRatio, tailMinor, tailMinorWith_borel_mul, gramMinor_borel_mul, norm_mul,
    mul_pow, hnorm]
  exact mul_div_mul_left _ _ hP

theorem gramRatio_unitary (i : ℕ) {κ : Langlands.GeneralLinear r ℂ}
    (hκ : κ ∈ unitaryCompact ℂ r) : gramRatio i (κ : Matrix (Fin r) (Fin r) ℂ) = 1 := by
  rw [gramRatio, gramMinor_unitary _ hκ, gramMinor_unitary _ hκ, div_one]

theorem gramRatio_pos (i : ℕ) (g : Langlands.GeneralLinear r ℂ) :
    0 < gramRatio i (g : Matrix (Fin r) (Fin r) ℂ) :=
  div_pos (gramMinor_pos _ g) (gramMinor_pos _ g)

/-! ## The family -/

/-- The phase `z/|z|` of a complex number. -/
def phase (z : ℂ) : ℂ :=
  z / ((‖z‖ : ℝ) : ℂ)

theorem phase_mul {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) : phase (z * w) = phase z * phase w := by
  have hz' : ((‖z‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  have hw' : ((‖w‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw)
  rw [phase, phase, phase, norm_mul, Complex.ofReal_mul]
  field_simp

/-- The shift `(r-1)/2 - i` of the exponent at the position `i`, from the square root of the
modulus character. -/
def rhoShift (r : ℕ) (i : Fin r) : ℂ :=
  ((r : ℂ) - 1) / 2 - ((i : ℕ) : ℂ)

/-- The left-invariant cutoff
`∏_m smoothTransition(cellRatio m y - ε_m) · φ(cellCoord y)`. -/
def cutoff (ε : Fin r → ℝ) (φ : (InversionRoot (Fin.revPerm : Equiv.Perm (Fin r)) → ℂ) → ℝ)
    (y : Matrix (Fin r) (Fin r) ℂ) : ℝ :=
  (∏ m : Fin r, Real.smoothTransition (cellRatio m y - ε m)) * φ (cellCoord y)

/-- The `B`-covariant factor `∏ᵢ (Qᵢ/|Qᵢ|)^{kᵢ} Hᵢ^{sᵢ + (r-1)/2 - i}` of the family. -/
def covariantFactor (k : Fin r → ℤ) (s : Fin r → ℂ) (y : Matrix (Fin r) (Fin r) ℂ) : ℂ :=
  ∏ i : Fin r, phase (rowRatio i y) ^ (k i) * ((gramRatio i y : ℝ) : ℂ) ^ (s i + rhoShift r i)

open Classical in
/-- The family on matrices: `cutoff · covariantFactor` on the open cell, `0` off it. -/
def sectionMatrix (k : Fin r → ℤ) (ε : Fin r → ℝ)
    (φ : (InversionRoot (Fin.revPerm : Equiv.Perm (Fin r)) → ℂ) → ℝ) (s : Fin r → ℂ)
    (y : Matrix (Fin r) (Fin r) ℂ) : ℂ :=
  if IsCell y then (cutoff ε φ y : ℂ) * covariantFactor k s y else 0

/-- The flat family `s ↦ F_s` on `GL_r(ℂ)`. -/
def openCellSection (k : Fin r → ℤ) (ε : Fin r → ℝ)
    (φ : (InversionRoot (Fin.revPerm : Equiv.Perm (Fin r)) → ℂ) → ℝ) (s : Fin r → ℂ)
    (g : Langlands.GeneralLinear r ℂ) : ℂ :=
  sectionMatrix k ε φ s (g : Matrix (Fin r) (Fin r) ℂ)

/-! ## Smoothness -/

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}

theorem contDiffAt_div_complex {f g : E → ℂ} (hf : ContDiffAt ℝ ∞ f x)
    (hg : ContDiffAt ℝ ∞ g x) (hx : g x ≠ 0) : ContDiffAt ℝ ∞ (fun y => f y / g y) x := by
  convert hf.mul (hg.inv hx) using 1
  funext y
  simp [div_eq_mul_inv]

theorem contDiffAt_zpow_complex {f : E → ℂ} (hf : ContDiffAt ℝ ∞ f x) (hx : f x ≠ 0) (u : ℤ) :
    ContDiffAt ℝ ∞ (fun y => f y ^ u) x := by
  rcases u with n | n
  · simp only [Int.ofNat_eq_natCast, zpow_natCast]
    exact hf.pow n
  · simp only [zpow_negSucc]
    exact (hf.pow (n + 1)).inv (pow_ne_zero _ hx)

theorem contDiffAt_ofReal_cpow {f : E → ℝ} (hf : ContDiffAt ℝ ∞ f x) (hpos : 0 < f x) (c : ℂ) :
    ContDiffAt ℝ ∞ (fun y => ((f y : ℝ) : ℂ) ^ c) x := by
  have hev : (fun y => ((f y : ℝ) : ℂ) ^ c) =ᶠ[𝓝 x]
      fun y => Complex.exp (((Real.log (f y) : ℝ) : ℂ) * c) := by
    filter_upwards [hf.continuousAt.eventually (lt_mem_nhds hpos)] with z hz
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hz.ne'), ← Complex.ofReal_log hz.le]
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev
  exact ((Complex.ofRealCLM.contDiff.contDiffAt.comp x (hf.log hpos.ne')).mul
    contDiffAt_const).cexp

theorem contDiffAt_phase {f : E → ℂ} (hf : ContDiffAt ℝ ∞ f x) (hx : f x ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => phase (f y)) x := by
  have hn : ContDiffAt ℝ ∞ (fun y => ((‖f y‖ : ℝ) : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x ((contDiffAt_norm ℝ hx).comp x hf)
  exact contDiffAt_div_complex hf hn (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx))

end Smooth

theorem contDiffAt_tailMinor (m : ℕ) (y : Matrix (Fin r) (Fin r) ℂ) :
    ContDiffAt ℝ ∞ (tailMinor m) y :=
  (contDiff_tailMinorWith m (firstCols m)).contDiffAt

theorem contDiffAt_cellRatio (m : ℕ) (g : Langlands.GeneralLinear r ℂ) :
    ContDiffAt ℝ ∞ (cellRatio m) (g : Matrix (Fin r) (Fin r) ℂ) :=
  ((contDiff_norm_sq ℝ).comp (contDiff_tailMinorWith m (firstCols m))).contDiffAt.div
    (contDiff_gramMinor m).contDiffAt (gramMinor_pos m g).ne'

theorem contDiffAt_cellCoord {y : Matrix (Fin r) (Fin r) ℂ} (hy : IsCell y) :
    ContDiffAt ℝ ∞ cellCoord y :=
  contDiffAt_pi.mpr fun _ => contDiffAt_div_complex
    (contDiff_tailMinorWith _ _).contDiffAt (contDiffAt_tailMinor _ _)
    (tailMinor_ne_zero hy _)

theorem contDiffAt_cutoff {ε : Fin r → ℝ}
    {φ : (InversionRoot (Fin.revPerm : Equiv.Perm (Fin r)) → ℂ) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {g : Langlands.GeneralLinear r ℂ} (hg : IsCell (g : Matrix (Fin r) (Fin r) ℂ)) :
    ContDiffAt ℝ ∞ (cutoff ε φ) (g : Matrix (Fin r) (Fin r) ℂ) := by
  have h1 : ContDiffAt ℝ ∞
      (fun y => ∏ m : Fin r, Real.smoothTransition (cellRatio m y - ε m))
      (g : Matrix (Fin r) (Fin r) ℂ) :=
    contDiffAt_prod fun m _ => Real.smoothTransition.contDiff.contDiffAt.comp _
      ((contDiffAt_cellRatio m g).sub contDiffAt_const)
  have h2 : ContDiffAt ℝ ∞ (fun y => φ (cellCoord y)) (g : Matrix (Fin r) (Fin r) ℂ) :=
    hφ.contDiffAt.comp _ (contDiffAt_cellCoord hg)
  exact h1.mul h2

theorem rowRatio_ne_zero {y : Matrix (Fin r) (Fin r) ℂ} (hy : IsCell y) (i : ℕ) :
    rowRatio i y ≠ 0 :=
  div_ne_zero (tailMinor_ne_zero hy i) (tailMinor_ne_zero hy (i + 1))

theorem contDiffAt_gramRatio (i : ℕ) (g : Langlands.GeneralLinear r ℂ) :
    ContDiffAt ℝ ∞ (gramRatio i) (g : Matrix (Fin r) (Fin r) ℂ) :=
  (contDiff_gramMinor _).contDiffAt.div (contDiff_gramMinor _).contDiffAt
    (gramMinor_pos _ g).ne'

theorem phase_ne_zero {z : ℂ} (hz : z ≠ 0) : phase z ≠ 0 :=
  div_ne_zero hz (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))

/-- The factor `(Qᵢ/|Qᵢ|)^{kᵢ}` is smooth on the open cell. -/
theorem contDiffAt_phase_rowRatio_zpow (u : ℤ) (i : ℕ) {y : Matrix (Fin r) (Fin r) ℂ}
    (hy : IsCell y) : ContDiffAt ℝ ∞ (fun y => phase (rowRatio i y) ^ u) y := by
  have hQ : ContDiffAt ℝ ∞ (rowRatio i) y :=
    contDiffAt_div_complex (contDiffAt_tailMinor _ _) (contDiffAt_tailMinor _ _)
      (tailMinor_ne_zero hy _)
  exact contDiffAt_zpow_complex (contDiffAt_phase hQ (rowRatio_ne_zero hy i))
    (phase_ne_zero (rowRatio_ne_zero hy i)) u

theorem contDiffAt_covariantFactor (k : Fin r → ℤ) (s : Fin r → ℂ)
    {g : Langlands.GeneralLinear r ℂ} (hg : IsCell (g : Matrix (Fin r) (Fin r) ℂ)) :
    ContDiffAt ℝ ∞ (covariantFactor k s) (g : Matrix (Fin r) (Fin r) ℂ) :=
  contDiffAt_prod fun i _ => (contDiffAt_phase_rowRatio_zpow (k i) i hg).mul
    (contDiffAt_ofReal_cpow (contDiffAt_gramRatio i g) (gramRatio_pos i g) _)

theorem contDiffAt_sectionMatrix (k : Fin r → ℤ) {ε : Fin r → ℝ} (hε : ∀ m, 0 < ε m)
    {φ : (InversionRoot (Fin.revPerm : Equiv.Perm (Fin r)) → ℂ) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (s : Fin r → ℂ) (g : Langlands.GeneralLinear r ℂ) :
    ContDiffAt ℝ ∞ (sectionMatrix k ε φ s) (g : Matrix (Fin r) (Fin r) ℂ) := by
  by_cases hc : IsCell (g : Matrix (Fin r) (Fin r) ℂ)
  · have hev : sectionMatrix k ε φ s =ᶠ[𝓝 (g : Matrix (Fin r) (Fin r) ℂ)]
        fun y => (cutoff ε φ y : ℂ) * covariantFactor k s y := by
      filter_upwards [isOpen_isCell.mem_nhds hc] with y hy
      simp only [sectionMatrix, hy, ↓reduceIte]
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp _ (contDiffAt_cutoff hφ hc)).mul
      (contDiffAt_covariantFactor k s hc)
  · have hc' : ∃ m : Fin r, tailMinor (m : ℕ) (g : Matrix (Fin r) (Fin r) ℂ) = 0 := by
      by_contra h
      push Not at h
      exact hc h
    obtain ⟨m, hm⟩ := hc'
    have hρ : cellRatio m (g : Matrix (Fin r) (Fin r) ℂ) < ε m := by
      rw [cellRatio, hm, norm_zero]
      simpa using hε m
    have hev : ∀ᶠ y in 𝓝 (g : Matrix (Fin r) (Fin r) ℂ), cellRatio m y < ε m :=
      (contDiffAt_cellRatio m g).continuousAt.eventually (gt_mem_nhds hρ)
    have hzero : sectionMatrix k ε φ s =ᶠ[𝓝 (g : Matrix (Fin r) (Fin r) ℂ)] fun _ => 0 := by
      filter_upwards [hev] with y hy
      unfold sectionMatrix
      split_ifs
      · rw [cutoff, Finset.prod_eq_zero (Finset.mem_univ m)
          (Real.smoothTransition.zero_of_nonpos (by linarith))]
        simp
      · rfl
    exact contDiffAt_const.congr_of_eventuallyEq hzero

/-! ## Covariance -/

theorem kpComplexCharacterFamily_apply (k : Fin r → ℤ) (s : Fin r → ℂ) (i : Fin r) (z : ℂˣ) :
    kpComplexCharacterFamily k s (i : ℕ) z = kpComplexCharacter (k i) (s i) z := by
  simp [kpComplexCharacterFamily]

theorem covariantFactor_borel_mul (k : Fin r → ℤ) (s : Fin r → ℂ) (a : Fin r → ℂˣ)
    (u : upperUnipotent r ℂ) (g : Langlands.GeneralLinear r ℂ)
    (hg : IsCell (g : Matrix (Fin r) (Fin r) ℂ)) :
    covariantFactor k s ((((Iwasawa.diagonalUnits a : Langlands.GeneralLinear r ℂ) *
        (u : Langlands.GeneralLinear r ℂ) : Langlands.GeneralLinear r ℂ) :
          Matrix (Fin r) (Fin r) ℂ) * (g : Matrix (Fin r) (Fin r) ℂ)) =
      principalSeriesCharacter ℂ r (kpComplexCharacterFamily k s) a *
        covariantFactor k s (g : Matrix (Fin r) (Fin r) ℂ) := by
  unfold covariantFactor principalSeriesCharacter
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [rowRatio_borel_mul, gramRatio_borel_mul, kpComplexCharacterFamily_apply,
    kpComplexCharacter, phase_mul (a i).ne_zero (rowRatio_ne_zero hg i), mul_zpow,
    Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg (Complex.normSq_nonneg _) (gramRatio_pos i g).le,
    Complex.finrank_real_complex, ← Complex.normSq_eq_norm_sq]
  have hN : ((Complex.normSq (a i : ℂ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Complex.normSq_pos.mpr (a i).ne_zero).ne'
  rw [Complex.cpow_add _ _ hN, rhoShift, phase]
  ring

theorem sectionMatrix_borel_mul (k : Fin r → ℤ) (ε : Fin r → ℝ)
    (φ : (InversionRoot (Fin.revPerm : Equiv.Perm (Fin r)) → ℂ) → ℝ) (s : Fin r → ℂ)
    (a : Fin r → ℂˣ) (u : upperUnipotent r ℂ) (g : Langlands.GeneralLinear r ℂ) :
    sectionMatrix k ε φ s ((((Iwasawa.diagonalUnits a : Langlands.GeneralLinear r ℂ) *
        (u : Langlands.GeneralLinear r ℂ) : Langlands.GeneralLinear r ℂ) :
          Matrix (Fin r) (Fin r) ℂ) * (g : Matrix (Fin r) (Fin r) ℂ)) =
      principalSeriesCharacter ℂ r (kpComplexCharacterFamily k s) a *
        sectionMatrix k ε φ s (g : Matrix (Fin r) (Fin r) ℂ) := by
  by_cases hg : IsCell (g : Matrix (Fin r) (Fin r) ℂ)
  · have hbg := (isCell_borel_mul_iff a u _).mpr hg
    simp only [sectionMatrix, hbg, hg, ↓reduceIte]
    rw [covariantFactor_borel_mul k s a u g hg]
    have hcut : cutoff ε φ ((((Iwasawa.diagonalUnits a : Langlands.GeneralLinear r ℂ) *
        (u : Langlands.GeneralLinear r ℂ) : Langlands.GeneralLinear r ℂ) :
          Matrix (Fin r) (Fin r) ℂ) * (g : Matrix (Fin r) (Fin r) ℂ)) =
        cutoff ε φ (g : Matrix (Fin r) (Fin r) ℂ) := by
      simp only [cutoff, cellRatio_borel_mul, cellCoord_borel_mul]
    rw [hcut]
    ring
  · have hbg : ¬ IsCell ((((Iwasawa.diagonalUnits a : Langlands.GeneralLinear r ℂ) *
        (u : Langlands.GeneralLinear r ℂ) : Langlands.GeneralLinear r ℂ) :
          Matrix (Fin r) (Fin r) ℂ) * (g : Matrix (Fin r) (Fin r) ℂ)) :=
      fun h => hg ((isCell_borel_mul_iff a u _).mp h)
    simp only [sectionMatrix, hbg, hg, ↓reduceIte, mul_zero]

/-! ## The flat family -/

theorem openCellSection_mem (k : Fin r → ℤ) {ε : Fin r → ℝ} (hε : ∀ m, 0 < ε m)
    {φ : (InversionRoot (Fin.revPerm : Equiv.Perm (Fin r)) → ℂ) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (s : Fin r → ℂ) :
    openCellSection k ε φ s ∈ principalSeries ℂ r (kpComplexCharacterFamily k s) := by
  refine ⟨contMDiff_of_contDiffOn (ψ := sectionMatrix k ε φ s) ?_ (fun g => rfl),
    fun a u g => ?_⟩
  · intro y hy
    obtain ⟨g, rfl⟩ := hy
    exact (contDiffAt_sectionMatrix k hε hφ s g).contDiffWithinAt
  · change sectionMatrix k ε φ s (((Iwasawa.diagonalUnits a : Langlands.GeneralLinear r ℂ) *
        (u : Langlands.GeneralLinear r ℂ) * g : Langlands.GeneralLinear r ℂ) :
          Matrix (Fin r) (Fin r) ℂ) = _
    rw [Units.val_mul]
    exact sectionMatrix_borel_mul k ε φ s a u g

theorem openCellSection_unitary (k : Fin r → ℤ) (ε : Fin r → ℝ)
    (φ : (InversionRoot (Fin.revPerm : Equiv.Perm (Fin r)) → ℂ) → ℝ) (s s' : Fin r → ℂ)
    {κ : Langlands.GeneralLinear r ℂ} (hκ : κ ∈ unitaryCompact ℂ r) :
    openCellSection k ε φ s κ = openCellSection k ε φ s' κ := by
  unfold openCellSection sectionMatrix covariantFactor
  simp only [gramRatio_unitary _ hκ, Complex.ofReal_one, Complex.one_cpow]

theorem isKPComplexFlatFamily_openCellSection (k : Fin r → ℤ) {ε : Fin r → ℝ}
    (hε : ∀ m, 0 < ε m)
    {φ : (InversionRoot (Fin.revPerm : Equiv.Perm (Fin r)) → ℂ) → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    IsKPComplexFlatFamily k (openCellSection k ε φ) :=
  ⟨fun s => openCellSection_mem k hε hφ s,
    fun s s' _ hκ => openCellSection_unitary k ε φ s s' hκ⟩

end Langlands.KazhdanPatterson.KPComplexOpenCell
