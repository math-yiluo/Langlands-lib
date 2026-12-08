import Langlands.Covering.KazhdanPatterson.KPComplexJacquetMinors
import Langlands.Covering.KazhdanPatterson.KPComplexJacquetOpenCellBridge

/-!
# Absolute convergence with polynomial weights on the open cell

For a principal-series function `G` of `GL_r(ℂ)` whose exponents decrease by more than `W / 2`
at each step, the product of the open-cell picture of `G` with any polynomial function of weight
at most `W` in the coordinates of the unipotent group is integrable. See the paired Markdown.
-/

noncomputable section

open scoped ComplexConjugate Matrix.Norms.Operator
open MeasureTheory

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.SeminormBound

open Langlands.Archimedean Langlands.GeneralLinear
open Langlands.KazhdanPatterson.WeightedPolynomial
open Langlands.Archimedean.ComplexPartialJacquet (IsPhasePower IsStrictlyDominant)
open Langlands.Global.RankinSelbergGlobal.ComplexJacquetChamberConvergence
  (radialChar sphericalMajorant sphericalMajorant_mem)

variable {r : ℕ}

local notation "M" => Matrix (Fin r) (Fin r) ℂ
local notation "G" => Langlands.GeneralLinear r ℂ

/-! ### Norm covariance -/

/-- The norm of `f` transforms on the left under the upper Borel subgroup like the radial
character with real exponents `t`. -/
def NormCov (t : ℕ → ℝ) (f : G → ℂ) : Prop :=
  ∀ (α : Fin r → ℂˣ) (u : upperUnipotent r ℂ) (x : G),
    ‖f (Iwasawa.diagonalUnits α * (u : G) * x)‖ =
      (∏ l : Fin r, ‖(α l : ℂ)‖ ^ (2 * (t l + ((r : ℝ) - 1) / 2 - (l : ℕ)))) * ‖f x‖

theorem radialChar_isPhasePower' (t : ℕ → ℝ) :
    IsPhasePower (radialChar t) (fun l => (t l : ℂ)) where
  eq l z := by simp [radialChar, ComplexGramFormula.norm_phaseUnit]
  one l := by simp [radialChar]
  norm_phase l z := by simp [radialChar, ComplexGramFormula.norm_phaseUnit]

theorem normCov_of_mem_principalSeries {χ : ℕ → ℂˣ → ℂ} {e : ℕ → ℂ} (hχ : IsPhasePower χ e)
    {f : G → ℂ} (hf : f ∈ principalSeries ℂ r χ) : NormCov (fun l => (e l).re) f := by
  intro α u x
  rw [hf.2, norm_mul, ComplexPartialJacquet.norm_principalSeriesCharacter hχ]

theorem normCov_sphericalMajorant (t : ℕ → ℝ) : NormCov t (sphericalMajorant r t) := by
  have h := normCov_of_mem_principalSeries (radialChar_isPhasePower' t)
    (sphericalMajorant_mem r t).1
  simpa using h

theorem sphericalMajorant_unitary' (t : ℕ → ℝ) {k : G} (hk : k ∈ unitaryCompact ℂ r) :
    sphericalMajorant r t k = 1 := by
  let κ : Matrix.unitaryGroup (Fin r) ℂ := ⟨k.val, hk⟩
  have hκ : Unitary.toUnits κ = k := Units.ext rfl
  rw [← hκ, sphericalMajorant, ComplexPrincipalSeriesExtension.extension_unitary]

/-- A continuous norm-covariant function is bounded by a multiple of the radial majorant. -/
theorem norm_le_sphericalMajorant_of_normCov {t : ℕ → ℝ} {f : G → ℂ} (hf : NormCov t f)
    {C : ℝ} (hC : ∀ k ∈ unitaryCompact ℂ r, ‖f k‖ ≤ C) (x : G) :
    ‖f x‖ ≤ C * ‖sphericalMajorant r t x‖ := by
  obtain ⟨α, u, k, hk, rfl⟩ := ComplexDuality.exists_diagonalUnits_mul_upperUnipotent_mul_unitary x
  rw [hf, normCov_sphericalMajorant t, sphericalMajorant_unitary' t hk, norm_one, mul_one,
    mul_comm C]
  exact mul_le_mul_of_nonneg_left (hC k hk)
    (Finset.prod_nonneg fun l _ => Real.rpow_nonneg (norm_nonneg _) _)

/-! ### Multiplication by minors -/

/-- The indicator of the last `a + 1` positions. -/
def lastIndicator (a : Fin r) (l : ℕ) : ℝ := if r - 1 - (a : ℕ) ≤ l then 1 else 0

theorem prod_norm_rowRev (a : Fin r) (α : Fin r → ℂˣ) :
    ∏ i : Fin ((a : ℕ) + 1), ‖(α (rowRev a i) : ℂ)‖ =
      ∏ l : Fin r, ‖(α l : ℂ)‖ ^ (2 * ((1 / 2 : ℝ) * lastIndicator a l)) := by
  have hpow : ∀ l : Fin r, ‖(α l : ℂ)‖ ^ (2 * ((1 / 2 : ℝ) * lastIndicator a l)) =
      if r - 1 - (a : ℕ) ≤ (l : ℕ) then ‖(α l : ℂ)‖ else 1 := by
    intro l
    unfold lastIndicator
    split_ifs <;> norm_num
  simp_rw [hpow]
  rw [← Finset.prod_filter]
  symm
  refine Finset.prod_bij (fun l hl => (⟨r - 1 - l, by
      have := (Finset.mem_filter.mp hl).2; have := a.isLt; have := l.isLt; omega⟩ :
      Fin ((a : ℕ) + 1))) ?_ ?_ ?_ ?_
  · intro l _; exact Finset.mem_univ _
  · intro l₁ h₁ l₂ h₂ h
    have h₁' := (Finset.mem_filter.mp h₁).2
    have h₂' := (Finset.mem_filter.mp h₂).2
    have := congrArg Fin.val h
    simp only at this
    have := l₁.isLt; have := l₂.isLt
    ext; omega
  · intro i _
    refine ⟨rowRev a i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · simp only [rowRev]; have := i.isLt; have := a.isLt; omega
    · ext; simp only [rowRev]; have := i.isLt; have := a.isLt; omega
  · intro l hl
    have hl' := (Finset.mem_filter.mp hl).2
    have heq : rowRev a ⟨r - 1 - (l : ℕ), by have := l.isLt; have := a.isLt; omega⟩ = l := by
      ext; simp only [rowRev]; have := l.isLt; omega
    rw [heq]

theorem continuous_minorFn (a b : Fin r) : Continuous (minorFn (r := r) a b) := by
  unfold minorFn
  have : Continuous fun g : M =>
      (Matrix.of fun i j : Fin ((a : ℕ) + 1) => g (rowRev a i) (colSel a b j)) :=
    continuous_matrix fun i j => (continuous_apply (colSel a b j)).comp
      (continuous_apply (rowRev a i))
  exact this.matrix_det

/-- Multiplication by a minor, possibly conjugated, raises the exponents by one half at the last
`a + 1` positions. -/
theorem NormCov.minor {t : ℕ → ℝ} {f : G → ℂ} (hf : NormCov t f) (a b : Fin r) (flag : Bool) :
    NormCov (t + fun l => (1 / 2 : ℝ) * lastIndicator a l)
      (fun g => (if flag then conj (minorFn a b (g : M)) else minorFn a b (g : M)) * f g) := by
  intro α u x
  have hminor : ‖minorFn a b (((Iwasawa.diagonalUnits α * (u : G) * x : G)) : M)‖ =
      (∏ i : Fin ((a : ℕ) + 1), ‖(α (rowRev a i) : ℂ)‖) * ‖minorFn a b (x : M)‖ := by
    rw [Units.val_mul, minorFn_iwasawa, norm_mul, norm_prod]
  have hnorm : ∀ g : G, ‖(if flag then conj (minorFn a b (g : M)) else minorFn a b (g : M))‖ =
      ‖minorFn a b (g : M)‖ := by
    intro g; cases flag <;> simp
  simp only [norm_mul, hnorm, hminor, hf α u x, prod_norm_rowRev]
  rw [show ∀ A B C D : ℝ, A * C * (B * D) = (B * A) * (C * D) from fun A B C D => by ring]
  congr 1
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [← Real.rpow_add (norm_pos_iff.mpr (α l).ne_zero)]
  congr 1
  simp only [Pi.add_apply]
  ring

/-! ### The monomial weights -/

/-- The function on `GL_r(ℂ)` whose open-cell picture is the monomial `l` times that of `F`:
each coordinate is replaced by the corresponding minor or its conjugate. -/
def minorProduct (l : List (Coord r × Bool)) (F : G → ℂ) : G → ℂ :=
  l.foldr (fun q F' g => (if q.2 then conj (minorFn q.1.1.1 q.1.1.2 (g : M))
    else minorFn q.1.1.1 q.1.1.2 (g : M)) * F' g) F

/-- The exponent shift of `minorProduct l`. -/
def monoShift (l : List (Coord r × Bool)) (m : ℕ) : ℝ :=
  (l.map fun q => (1 / 2 : ℝ) * lastIndicator q.1.1.1 m).sum

theorem normCov_minorProduct {t : ℕ → ℝ} {F : G → ℂ} (hF : NormCov t F) :
    ∀ l : List (Coord r × Bool), NormCov (t + monoShift l) (minorProduct l F)
  | [] => by
    have hs : t + monoShift ([] : List (Coord r × Bool)) = t := by
      funext m; simp [monoShift]
    rw [hs]; exact hF
  | q :: l => by
    have h := (normCov_minorProduct hF l).minor q.1.1.1 q.1.1.2 q.2
    have hs : t + monoShift (q :: l) =
        t + monoShift l + fun m => (1 / 2 : ℝ) * lastIndicator q.1.1.1 m := by
      funext m; simp only [monoShift, List.map_cons, List.sum_cons, Pi.add_apply]; ring
    rw [hs]
    exact h

theorem continuous_minorProduct {F : G → ℂ} (hF : Continuous F) :
    ∀ l : List (Coord r × Bool), Continuous (minorProduct l F)
  | [] => hF
  | q :: l => by
    have hm : Continuous fun g : G => minorFn q.1.1.1 q.1.1.2 (g : M) :=
      (continuous_minorFn _ _).comp Units.continuous_val
    have h := continuous_minorProduct hF l
    change Continuous fun g : G => (if q.2 then conj (minorFn q.1.1.1 q.1.1.2 (g : M))
      else minorFn q.1.1.1 q.1.1.2 (g : M)) * minorProduct l F g
    by_cases hq : q.2 = true
    · simp only [hq, ite_true]
      exact (Complex.continuous_conj.comp hm).mul h
    · simp only [hq]
      exact hm.mul h

theorem coordFun_eq_minorFn (q : Coord r × Bool) (x : Coord r → ℂ) :
    coordFun q x = if q.2 then conj (minorFn q.1.1.1 q.1.1.2
      (((weylLong r ℂ : G) : M) * unipMat x)) else minorFn q.1.1.1 q.1.1.2
      (((weylLong r ℂ : G) : M) * unipMat x) := by
  have hlt : q.1.1.1 < q.1.1.2 := (isInversionRoot_revPerm_iff _ _).1 q.1.2
  rw [minorFn_weylLong_unipMat hlt.le, unipMat_apply, dite_eq_left hlt]
  rfl

theorem monoFun_mul_nPic (l : List (Coord r × Bool)) (F : G → ℂ) (x : Coord r → ℂ) :
    monoFun l x * nPic F x = nPic (minorProduct l F) x := by
  induction l with
  | nil => simp [monoFun, minorProduct]
  | cons q l ih =>
    have hm : monoFun (q :: l) x = coordFun q x * monoFun l x := by simp [monoFun]
    rw [hm, mul_assoc, ih]
    simp only [nPic, minorProduct, List.foldr_cons]
    rw [coordFun_eq_minorFn, Units.val_mul, unip_val]

theorem monoShift_succ_sub_le (l : List (Coord r × Bool)) (m : ℕ) :
    monoShift l (m + 1) - monoShift l m ≤ (1 / 2 : ℝ) * l.length ∧
      monoShift l m ≤ monoShift l (m + 1) := by
  induction l with
  | nil => simp [monoShift]
  | cons q l ih =>
    simp only [monoShift, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    have h1 : lastIndicator q.1.1.1 (m + 1) - lastIndicator q.1.1.1 m ≤ 1 ∧
        lastIndicator q.1.1.1 m ≤ lastIndicator q.1.1.1 (m + 1) := by
      unfold lastIndicator
      by_cases h1 : r - 1 - (q.1.1.1 : ℕ) ≤ m <;> by_cases h2 : r - 1 - (q.1.1.1 : ℕ) ≤ m + 1 <;>
        simp [h1, h2] <;> omega
    push_cast
    constructor <;> nlinarith [ih.1, ih.2, h1.1, h1.2]

theorem length_le_monoWeight (l : List (Coord r × Bool)) :
    l.length ≤ monoWeight (coordHt (r := r)) l := by
  induction l with
  | nil => simp [monoWeight]
  | cons q l ih =>
    simp only [monoWeight, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    have : 1 ≤ coordHt q.1 := by
      have hlt : q.1.1.1 < q.1.1.2 := (isInversionRoot_revPerm_iff _ _).1 q.1.2
      simp only [coordHt]
      have : (q.1.1.1 : ℕ) < q.1.1.2 := hlt
      omega
    omega

/-! ### Integrability -/

/-- The parameters whose adjacent differences have real part larger than `L`. -/
def IsDeep (L : ℝ) (s : Fin r → ℂ) : Prop :=
  ∀ i j : Fin r, (j : ℕ) = i + 1 → L < (s i - s j).re

theorem continuous_unip : Continuous (unip (r := r)) := by
  unfold unip
  exact continuous_subtype_val.comp
    (inversionCoordinates (F := ℂ) (Fin.revPerm : Equiv.Perm (Fin r))).symm.continuous

theorem continuous_nPic {F : G → ℂ} (hF : Continuous F) : Continuous (nPic F) :=
  hF.comp (continuous_const.mul continuous_unip)

/-- The measure of the Kazhdan–Patterson coordinates. -/
abbrev coordMeasure (r : ℕ) : Measure (Coord r → ℂ) := kpComplexCoordinateMeasure (Coord r)

theorem integrable_nPic_sphericalMajorant {n : ℕ} (t : ℕ → ℝ)
    (ht : IsStrictlyDominant (fun l => (t l : ℂ)) n) :
    Integrable (nPic (sphericalMajorant (n + 1) t)) (coordMeasure (n + 1)) := by
  have h := integrable_kpComplexCoordinateJacquetIntegrand (radialChar_isPhasePower' t) ht
    (sphericalMajorant_mem (n + 1) t).1.1.continuous (sphericalMajorant_mem (n + 1) t).1.2
  refine h.norm.mono' (continuous_nPic
    (sphericalMajorant_mem (n + 1) t).1.1.continuous).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [kpComplexCoordinateJacquetIntegrand_eq_nPic, norm_mul]
  simp

/-- **Polynomial weights.** If the adjacent exponent differences exceed `W / 2`, the open-cell
picture of a principal-series function times a polynomial function of weight at most `W` is
integrable. -/
theorem integrable_mul_nPic {n : ℕ} (k : Fin (n + 1) → ℤ) {s : Fin (n + 1) → ℂ} {W : ℕ}
    (hs : IsDeep ((W : ℝ) / 2) s) {F : Langlands.GeneralLinear (n + 1) ℂ → ℂ}
    (hF : F ∈ principalSeries ℂ (n + 1) (kpComplexCharacterFamily k s))
    {p : PolyFun (n + 1)} (hp : p ∈ wS (n + 1) W) :
    Integrable (fun x => p x * nPic F x) (coordMeasure (n + 1)) := by
  induction hp using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨l, hl, rfl⟩ := hf
    simp_rw [monoFun_mul_nPic]
    set t : ℕ → ℝ := fun m => (kpExponent s m).re + monoShift l m
    have hcov : NormCov t (minorProduct l F) :=
      normCov_minorProduct (normCov_of_mem_principalSeries
        (kpComplexCharacterFamily_isPhasePower k s) hF) l
    have hcont := continuous_minorProduct hF.1.continuous l
    obtain ⟨C, hC⟩ := ComplexPartialJacquet.exists_bound_unitaryCompact hcont
    have hlen : (l.length : ℝ) ≤ W := by
      have := length_le_monoWeight (r := n + 1) l
      exact_mod_cast (Nat.cast_le.mpr this).trans (by exact_mod_cast hl)
    have hdom : IsStrictlyDominant (fun m => (t m : ℂ)) n := by
      intro m hm
      simp only [Complex.ofReal_re, t]
      have h1 := monoShift_succ_sub_le l m
      have h2 := hs ⟨m, by omega⟩ ⟨m + 1, by omega⟩ rfl
      simp only [kpExponent, show m < n + 1 by omega, show m + 1 < n + 1 by omega, dite_true,
        Complex.sub_re] at h2 ⊢
      nlinarith [h1.1]
    refine ((integrable_nPic_sphericalMajorant t hdom).norm.const_mul C).mono'
      (continuous_nPic hcont).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    exact norm_le_sphericalMajorant_of_normCov hcov hC _
  | zero => simp
  | add f g _ _ hf hg =>
    convert hf.add hg using 1
    funext x; simp [add_mul]
  | smul c f _ hf => simpa [smul_mul_assoc, mul_assoc] using hf.const_mul c

end Langlands.KazhdanPatterson.SeminormBound
