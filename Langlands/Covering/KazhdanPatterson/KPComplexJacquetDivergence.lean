import Langlands.Covering.KazhdanPatterson.KPComplexJacquetIntegrationByParts

/-!
# The vector field of the first-order formula: polynomiality and divergence

The entries of `n(x) X n(x)⁻¹` and of the vector field `π_𝔫(n X n⁻¹) n` are polynomial
functions of the coordinates, holomorphic in them, and the real divergence of the vector field
is `2 Re ∑_{c<d} (M_dd - M_cc)` with `M = n X n⁻¹`. See the paired Markdown.
-/

noncomputable section

open scoped ComplexConjugate Matrix.Norms.Operator
open MeasureTheory

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.SeminormBound

open Langlands.Archimedean Langlands.GeneralLinear
open Langlands.KazhdanPatterson.WeightedPolynomial

variable {r : ℕ}

local notation "M" => Matrix (Fin r) (Fin r) ℂ
local notation "G" => Langlands.GeneralLinear r ℂ

/-! ### Matrices of polynomial functions -/

/-- The strictly upper triangular part of a matrix of functions. -/
def suPartHat (A : Matrix (Fin r) (Fin r) (PolyFun r)) : Matrix (Fin r) (Fin r) (PolyFun r) :=
  fun i j => if i < j then A i j else 0

/-- The matrix of functions `n X n⁻¹`. -/
def conjHat (X : M) : Matrix (Fin r) (Fin r) (PolyFun r) :=
  nHat false * constMat X * nInv false

/-- The matrix of functions `π_𝔫(n X n⁻¹) n`. -/
def vHat (X : M) : Matrix (Fin r) (Fin r) (PolyFun r) := suPartHat (conjHat X) * nHat false

theorem evalMat_conjHat (X : M) (x : Coord r → ℂ) : evalMat x (conjHat X) = conjMat X x := by
  rw [conjHat, map_mul, map_mul, evalMat_nHat_false, evalMat_constMat]
  rfl

theorem evalMat_vHat (X : M) (x : Coord r → ℂ) : evalMat x (vHat X) = vMat X x := by
  rw [vHat, map_mul, evalMat_nHat_false, vMat, ← evalMat_conjHat]
  congr 1
  ext i j
  simp only [evalMat_apply, suPartHat, suPart]
  split_ifs <;> rfl

theorem isWMat_suPartHat {δ : ℤ} {A : Matrix (Fin r) (Fin r) (PolyFun r)} (hA : IsWMat δ A) :
    IsWMat δ (suPartHat A) := by
  intro a b
  unfold suPartHat
  split_ifs
  · exact hA a b
  · exact Submodule.zero_mem _

theorem isWMat_constMat_of_le {δ : ℤ} (X : M) (hδ : (r : ℤ) ≤ δ + 1) : IsWMat δ (constMat X) :=
  isWMat_constMat X fun a b h => by
    exfalso; have := a.isLt; have := b.isLt; omega

theorem isWMat_constMat_single {b k : Fin r} : IsWMat ((b : ℤ) - k) (constMat (Matrix.single b k (1 : ℂ))) :=
  isWMat_constMat _ fun a c h => by
    rw [Matrix.single_apply, ite_eq_right_iff]
    rintro ⟨rfl, rfl⟩
    linarith

theorem isWMat_conjHat {δ : ℤ} {X : M} (hX : IsWMat δ (constMat X)) : IsWMat δ (conjHat X) := by
  have h := ((isWMat_nHat false).mul hX).mul (isWMat_nInv false)
  simp only [zero_add, add_zero] at h
  exact h

theorem isWMat_vHat {δ : ℤ} {X : M} (hX : IsWMat δ (constMat X)) : IsWMat δ (vHat X) := by
  have h := (isWMat_suPartHat (isWMat_conjHat hX)).mul (isWMat_nHat false)
  simp only [add_zero] at h
  exact h

/-- The vector field `x ↦ π_𝔫(n X n⁻¹) n` in coordinates. -/
def vField (X : M) (x : Coord r → ℂ) : Coord r → ℂ := coordsOf (vMat X x)

theorem vField_mem_wS {δ : ℤ} {X : M} (hX : IsWMat δ (constMat X)) (p : Coord r) :
    (fun x => vField X x p) ∈ wS r (coordHt p + δ) := by
  have h := isWMat_vHat hX p.1.1 p.1.2
  have hp : (coordHt p : ℤ) = (p.1.2 : ℤ) - p.1.1 := by
    have : (p.1.1 : ℕ) < p.1.2 := ((isInversionRoot_revPerm_iff _ _).1 p.2)
    simp only [coordHt]; omega
  rw [hp]
  convert h using 1
  funext x
  rw [vField, coordsOf, ← evalMat_vHat, evalMat_apply]

/-! ### Holomorphy in the coordinates -/

/-- A matrix-valued function of the coordinates whose entries are complex differentiable. -/
def HolEntries (A : (Coord r → ℂ) → M) : Prop := ∀ i j : Fin r, Differentiable ℂ fun x => A x i j

theorem HolEntries.add {A B : (Coord r → ℂ) → M} (hA : HolEntries A) (hB : HolEntries B) :
    HolEntries fun x => A x + B x := fun i j => (hA i j).add (hB i j)

theorem HolEntries.sub {A B : (Coord r → ℂ) → M} (hA : HolEntries A) (hB : HolEntries B) :
    HolEntries fun x => A x - B x := fun i j => (hA i j).sub (hB i j)

theorem HolEntries.mul {A B : (Coord r → ℂ) → M} (hA : HolEntries A) (hB : HolEntries B) :
    HolEntries fun x => A x * B x := fun i j => by
  simp only [Matrix.mul_apply]
  exact Differentiable.fun_sum fun k _ => (hA i k).mul (hB k j)

theorem HolEntries.const (C : M) : HolEntries fun _ : Coord r → ℂ => C :=
  fun _ _ => differentiable_const _

theorem HolEntries.pow {A : (Coord r → ℂ) → M} (hA : HolEntries A) :
    ∀ n : ℕ, HolEntries fun x => A x ^ n
  | 0 => by simpa using HolEntries.const (1 : M)
  | n + 1 => by simpa [pow_succ] using (HolEntries.pow hA n).mul hA

theorem HolEntries.sum {ι : Type*} (t : Finset ι) {A : ι → (Coord r → ℂ) → M}
    (hA : ∀ i ∈ t, HolEntries (A i)) : HolEntries fun x => ∑ i ∈ t, A i x := fun a b => by
  simp only [Matrix.sum_apply]
  exact Differentiable.fun_sum fun i hi => hA i hi a b

theorem holEntries_unipMat : HolEntries (unipMat (r := r)) := by
  intro i j
  simp only [unipMat_apply]
  split_ifs
  · exact differentiable_apply _
  · exact differentiable_const _
  · exact differentiable_const _

theorem nInvMat_eq (x : Coord r → ℂ) : nInvMat x = ∑ m ∈ Finset.range r, (1 - unipMat x) ^ m := by
  rw [nInvMat, nInv, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_pow, nStrict, map_sub, map_one, evalMat_nHat_false]

theorem holEntries_nInvMat : HolEntries (nInvMat (r := r)) := by
  have h : HolEntries fun x : Coord r → ℂ => ∑ m ∈ Finset.range r, (1 - unipMat x) ^ m :=
    HolEntries.sum _ fun m _ => ((HolEntries.const 1).sub holEntries_unipMat).pow m
  intro i j
  simpa [nInvMat_eq] using h i j

theorem holEntries_conjMat (X : M) : HolEntries (conjMat X) :=
  (holEntries_unipMat.mul (HolEntries.const X)).mul holEntries_nInvMat

theorem holEntries_vMat (X : M) : HolEntries (vMat X) := by
  have h : HolEntries fun x => suPart (conjMat X x) := fun i j => by
    show Differentiable ℂ fun x => (if i < j then conjMat X x i j else 0)
    split_ifs
    · exact holEntries_conjMat X i j
    · exact differentiable_const _
  exact h.mul holEntries_unipMat

theorem differentiable_vField (X : M) (p : Coord r) :
    Differentiable ℂ fun x => vField X x p :=
  holEntries_vMat X p.1.1 p.1.2

/-! ### The derivative of `n X n⁻¹` along a right-invariant field -/

/-- The right-invariant field `x ↦ E_{cd} n(x)` in coordinates. -/
def xi (c d : Fin r) (x : Coord r → ℂ) : Coord r → ℂ :=
  coordsOf (Matrix.single c d (1 : ℂ) * unipMat x)

theorem single_mul_unipMat_strictUpper {c d : Fin r} (hcd : c < d) (x : Coord r → ℂ)
    (i j : Fin r) (h : ¬ i < j) : (Matrix.single c d (1 : ℂ) * unipMat x) i j = 0 := by
  by_cases hic : i = c
  · subst hic
    rw [Matrix.single_mul_apply_same, one_mul, unipMat_apply]
    have hjd : j < d := lt_of_le_of_lt (not_lt.mp h) hcd
    simp [not_lt.mpr hjd.le, hjd.ne']
  · exact Matrix.single_mul_apply_of_ne _ _ _ _ _ hic _

theorem matOf_add (v w : Coord r → ℂ) : matOf (v + w) = matOf v + matOf w := by
  ext i j; by_cases h : i < j <;> simp [matOf, h]

theorem matOf_smul (t : ℂ) (v : Coord r → ℂ) : matOf (t • v) = t • matOf v := by
  ext i j; by_cases h : i < j <;> simp [matOf, h]

theorem unipMat_add (x v : Coord r → ℂ) : unipMat (x + v) = unipMat x + matOf v := by
  rw [unipMat_eq, unipMat_eq, matOf_add, add_assoc]

theorem unipMat_add_smul_xi {c d : Fin r} (hcd : c < d) (x : Coord r → ℂ) (t : ℂ) :
    unipMat (x + t • xi c d x) = (1 + t • Matrix.single c d (1 : ℂ)) * unipMat x := by
  rw [unipMat_add, matOf_smul, xi, matOf_coordsOf (single_mul_unipMat_strictUpper hcd x),
    add_mul, one_mul, smul_mul_assoc]

theorem single_mul_single_self {c d : Fin r} (hcd : c < d) :
    Matrix.single c d (1 : ℂ) * Matrix.single c d (1 : ℂ) = 0 :=
  Matrix.single_mul_single_of_ne (1 : ℂ) c d c hcd.ne' 1

theorem nInvMat_add_smul_xi {c d : Fin r} (hcd : c < d) (x : Coord r → ℂ) (t : ℂ) :
    nInvMat (x + t • xi c d x) = nInvMat x * (1 - t • Matrix.single c d (1 : ℂ)) := by
  set E := Matrix.single c d (1 : ℂ)
  set y := x + t • xi c d x
  have hAC : unipMat y * (nInvMat x * (1 - t • E)) = 1 := by
    rw [unipMat_add_smul_xi hcd, mul_assoc, ← mul_assoc (unipMat x), unipMat_mul_nInvMat,
      one_mul, add_mul, one_mul, mul_sub, mul_one, smul_mul_smul, single_mul_single_self hcd,
      smul_zero, sub_zero]
    abel
  calc nInvMat y = nInvMat y * (unipMat y * (nInvMat x * (1 - t • E))) := by rw [hAC, mul_one]
    _ = (nInvMat y * unipMat y) * (nInvMat x * (1 - t • E)) := by rw [mul_assoc]
    _ = _ := by rw [nInvMat_mul_unipMat, one_mul]

theorem conjMat_add_smul_xi {c d : Fin r} (hcd : c < d) (X : M) (x : Coord r → ℂ) (t : ℂ) :
    conjMat X (x + t • xi c d x) =
      (1 + t • Matrix.single c d (1 : ℂ)) * conjMat X x * (1 - t • Matrix.single c d (1 : ℂ)) := by
  rw [conjMat, unipMat_add_smul_xi hcd, nInvMat_add_smul_xi hcd, conjMat]
  simp only [mul_assoc]

theorem conjMat_add_smul_xi_apply {c d : Fin r} (hcd : c < d) (X : M) (x : Coord r → ℂ) (t : ℂ) :
    conjMat X (x + t • xi c d x) c d = conjMat X x c d +
      t * (conjMat X x d d - conjMat X x c c) - t ^ 2 * conjMat X x d c := by
  rw [conjMat_add_smul_xi hcd]
  set A := conjMat X x
  set E := Matrix.single c d (1 : ℂ)
  have h : (1 + t • E) * A * (1 - t • E) = A + t • (E * A) - t • (A * E) - t ^ 2 • (E * A * E) := by
    simp only [add_mul, one_mul, mul_sub, mul_one, smul_mul_assoc, mul_smul_comm]
    module
  rw [h]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, E,
    Matrix.single_mul_apply_same, Matrix.mul_single_apply_same, Matrix.single_mul_mul_single,
    Matrix.single_apply_same, one_mul, mul_one]
  ring

theorem fderiv_conjMat_xi {c d : Fin r} (hcd : c < d) (X : M) (x : Coord r → ℂ) :
    fderiv ℂ (fun z => conjMat X z c d) x (xi c d x) = conjMat X x d d - conjMat X x c c := by
  have hline : HasDerivAt (fun t : ℂ => x + t • xi c d x) (xi c d x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (xi c d x)).const_add x
  have hφ := ((holEntries_conjMat X c d) x).hasFDerivAt
  have h0 : x + (0 : ℂ) • xi c d x = x := by simp
  rw [← h0] at hφ
  have H1 := hφ.comp_hasDerivAt (0 : ℂ) hline
  have H2 : HasDerivAt (fun t : ℂ => conjMat X (x + t • xi c d x) c d)
      (conjMat X x d d - conjMat X x c c) 0 := by
    simp_rw [conjMat_add_smul_xi_apply hcd]
    have h1 : HasDerivAt (fun t : ℂ => t * (conjMat X x d d - conjMat X x c c))
        (conjMat X x d d - conjMat X x c c) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).mul_const (conjMat X x d d - conjMat X x c c)
    have h2 : HasDerivAt (fun t : ℂ => t ^ 2 * conjMat X x d c) 0 0 := by
      simpa using ((hasDerivAt_pow 2 (0 : ℂ)).mul_const (conjMat X x d c))
    convert ((h1.const_add (conjMat X x c d)).sub h2) using 1
    simp
  rw [h0] at H1
  exact H1.unique H2

/-! ### The divergence -/

/-- The holomorphic divergence of a vector field. -/
def holDiv (y : (Coord r → ℂ) → (Coord r → ℂ)) (x : Coord r → ℂ) : ℂ :=
  ∑ p, fderiv ℂ (fun z => y z p) x (basisVec p)

/-- The diagonal combination `∑_{c<d} (M_dd - M_cc)` of `M = n X n⁻¹`. -/
def divTerm (X : M) (x : Coord r → ℂ) : ℂ :=
  ∑ c : Fin r, ∑ d : Fin r, if c < d then conjMat X x d d - conjMat X x c c else 0

theorem eq_sum_basisVec_complex (v : Coord r → ℂ) : v = ∑ p, v p • basisVec p := by
  funext q
  simp only [Finset.sum_apply, Pi.smul_apply, basisVec, Pi.single_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero]
  rw [Finset.sum_ite_eq]; simp

theorem xi_apply (c d : Fin r) (x : Coord r → ℂ) (p : Coord r) :
    xi c d x p = if p.1.1 = c then unipMat x d p.1.2 else 0 := by
  simp only [xi, coordsOf]
  split_ifs with h
  · rw [h, Matrix.single_mul_apply_same, one_mul]
  · exact Matrix.single_mul_apply_of_ne _ _ _ _ _ h _

theorem fderiv_unipMat_entry (x v : Coord r → ℂ) (k b : Fin r) :
    fderiv ℂ (fun z => unipMat z k b) x v = matOf v k b := by
  by_cases h : k < b
  · have hf : (fun z : Coord r → ℂ => unipMat z k b) = fun z => z (coordAt k b h) := by
      funext z; rw [unipMat_apply, dite_eq_left h]
    rw [hf, (hasFDerivAt_apply (𝕜 := ℂ) (coordAt k b h) x).fderiv]
    simp [matOf, h]
  · have hf : (fun z : Coord r → ℂ => unipMat z k b) = fun _ => if k = b then 1 else 0 := by
      funext z; rw [unipMat_apply, dite_eq_right h]
    rw [hf, (hasFDerivAt_const (if k = b then (1 : ℂ) else 0) x).fderiv]
    simp [matOf, h]

theorem holDiv_vField (X : M) (x : Coord r → ℂ) : holDiv (vField X) x = divTerm X x := by
  have hM : ∀ a k : Fin r, DifferentiableAt ℂ (fun z => conjMat X z a k) x :=
    fun a k => (holEntries_conjMat X a k) x
  have hN : ∀ k b : Fin r, DifferentiableAt ℂ (fun z => unipMat z k b) x :=
    fun k b => holEntries_unipMat k b x
  -- the derivative of each coordinate of the field along its own direction
  have hcoord : ∀ p : Coord r, fderiv ℂ (fun z => vField X z p) x (basisVec p) =
      ∑ k : Fin r, if p.1.1 < k then
        fderiv ℂ (fun z => conjMat X z p.1.1 k) x (basisVec p) * unipMat x k p.1.2 else 0 := by
    intro p
    have hfun : (fun z => vField X z p) = fun z => ∑ k : Fin r,
        (if p.1.1 < k then conjMat X z p.1.1 k else 0) * unipMat z k p.1.2 := by
      funext z
      simp only [vField, coordsOf, vMat]
      rw [Matrix.mul_apply]
      rfl
    rw [hfun, fderiv_fun_sum (fun k _ => by
      split_ifs
      · exact (hM _ _).mul (hN _ _)
      · simp)]
    simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with hk
    · rw [fderiv_fun_mul (hM _ _) (hN _ _)]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
        fderiv_unipMat_entry]
      have h0 : matOf (basisVec p) k p.1.2 = 0 := by
        simp only [matOf]
        split_ifs with hkb
        · simp only [basisVec, Pi.single_apply]
          rw [if_neg]
          intro h
          have := congrArg (fun q : Coord r => (q.1.1 : ℕ)) h
          simp [coordAt] at this
          exact absurd this (ne_of_gt hk)
        · rfl
      rw [h0]; ring
    · simp
  -- the right-invariant fields
  have hxi : ∀ a k : Fin r, a < k →
      fderiv ℂ (fun z => conjMat X z a k) x (xi a k x) =
        ∑ p : Coord r, if p.1.1 = a then
          fderiv ℂ (fun z => conjMat X z a k) x (basisVec p) * unipMat x k p.1.2 else 0 := by
    intro a k hak
    conv_lhs => rw [eq_sum_basisVec_complex (xi a k x)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_smul, xi_apply, smul_eq_mul]
    split_ifs <;> ring
  unfold holDiv divTerm
  simp_rw [hcoord]
  have hrhs : ∀ c d : Fin r, (if c < d then conjMat X x d d - conjMat X x c c else 0) =
      if c < d then ∑ p : Coord r, if p.1.1 = c then
        fderiv ℂ (fun z => conjMat X z c d) x (basisVec p) * unipMat x d p.1.2 else 0 else 0 := by
    intro c d
    split_ifs with h
    · rw [← hxi c d h, fderiv_conjMat_xi h]
    · rfl
  simp_rw [hrhs]
  -- exchange the sums
  set T : Fin r → Fin r → Coord r → ℂ := fun c d p =>
    fderiv ℂ (fun z => conjMat X z c d) x (basisVec p) * unipMat x d p.1.2 with hT
  set Gs : Fin r → Fin r → Coord r → ℂ := fun c d p =>
    if p.1.1 = c ∧ c < d then T c d p else 0 with hGs
  have hLHS : ∀ p : Coord r, ∑ k : Fin r, (if p.1.1 < k then T p.1.1 k p else 0) =
      ∑ d : Fin r, ∑ c : Fin r, Gs c d p := by
    intro p
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_eq_single p.1.1]
    · simp [hGs]
    · intro c _ hc; simp [hGs, Ne.symm hc]
    · simp
  have hRHS : ∀ c d : Fin r, (if c < d then ∑ p : Coord r, (if p.1.1 = c then T c d p else 0)
      else 0) = ∑ p : Coord r, Gs c d p := by
    intro c d
    split_ifs with h
    · refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hp : p.1.1 = c <;> simp [hGs, hp, h]
    · simp [hGs, h]
  rw [Finset.sum_congr rfl fun p _ => hLHS p,
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => hRHS c d]
  calc ∑ p : Coord r, ∑ d : Fin r, ∑ c : Fin r, Gs c d p
      = ∑ p : Coord r, ∑ c : Fin r, ∑ d : Fin r, Gs c d p :=
        Finset.sum_congr rfl fun p _ => Finset.sum_comm
    _ = ∑ c : Fin r, ∑ p : Coord r, ∑ d : Fin r, Gs c d p := Finset.sum_comm
    _ = ∑ c : Fin r, ∑ d : Fin r, ∑ p : Coord r, Gs c d p :=
        Finset.sum_congr rfl fun c _ => Finset.sum_comm

theorem divR_eq_two_re_holDiv {y : (Coord r → ℂ) → (Coord r → ℂ)}
    (hy : ∀ p, Differentiable ℂ fun z => y z p) (x : Coord r → ℂ) :
    divR y x = 2 * ((holDiv y x).re : ℂ) := by
  have hre : ∀ p v, fderiv ℝ (fun z => ((y z p).re : ℂ)) x v =
      ((fderiv ℂ (fun z => y z p) x v).re : ℂ) := by
    intro p v
    have h1 := ((hy p x).restrictScalars ℝ).hasFDerivAt
    have h2 := (Complex.ofRealCLM.comp Complex.reCLM).hasFDerivAt.comp x h1
    rw [show (fun z => ((y z p).re : ℂ)) = (Complex.ofRealCLM.comp Complex.reCLM) ∘
      (fun z => y z p) from rfl, h2.fderiv]
    simp [(hy p x).fderiv_restrictScalars ℝ]
  have him : ∀ p v, fderiv ℝ (fun z => ((y z p).im : ℂ)) x v =
      ((fderiv ℂ (fun z => y z p) x v).im : ℂ) := by
    intro p v
    have h1 := ((hy p x).restrictScalars ℝ).hasFDerivAt
    have h2 := (Complex.ofRealCLM.comp Complex.imCLM).hasFDerivAt.comp x h1
    rw [show (fun z => ((y z p).im : ℂ)) = (Complex.ofRealCLM.comp Complex.imCLM) ∘
      (fun z => y z p) from rfl, h2.fderiv]
    simp [(hy p x).fderiv_restrictScalars ℝ]
  unfold divR holDiv
  simp only [hre, him, map_smul, smul_eq_mul, Complex.mul_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_add]
  rw [Complex.re_sum]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

/-- **The divergence of the first-order vector field.** -/
theorem divR_vField (X : M) (x : Coord r → ℂ) :
    divR (vField X) x = 2 * ((divTerm X x).re : ℂ) := by
  rw [divR_eq_two_re_holDiv (differentiable_vField X), holDiv_vField]

end Langlands.KazhdanPatterson.SeminormBound
