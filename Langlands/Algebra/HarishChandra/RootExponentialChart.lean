import Langlands.Algebra.HarishChandra.PolynomialFormalInverse
import Mathlib.Algebra.Algebra.Rat
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Nilpotent.Exp
import Mathlib.RingTheory.PowerSeries.Inverse

/-! # Polynomial charts from ordered root exponentials -/

noncomputable section

namespace Langlands.Algebra.HarishChandra.RootExponentialChart

open MvPolynomial
open scoped Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A B : Type*} [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B]

/-- The exponential polynomial through degree `N + 1`. A nilpotent matrix
whose `(N + 2)`nd power vanishes has this exponential. -/
def truncatedExp (N : ℕ) (D : Matrix ι ι A) (z : A) : Matrix ι ι A :=
  ∑ n ∈ Finset.range (N + 2), (algebraMap ℚ A (n.factorial : ℚ)⁻¹ * z ^ n) • D ^ n

theorem truncatedExp_eq_exp (N : ℕ) (D : Matrix ι ι A) (z : A)
    (hD : D ^ (N + 2) = 0) : truncatedExp N D z = IsNilpotent.exp (z • D) := by
  have hz : (z • D) ^ (N + 2) = 0 := by rw [smul_pow, hD, smul_zero]
  rw [IsNilpotent.exp_eq_sum hz]
  unfold truncatedExp
  apply Finset.sum_congr rfl
  intro n _
  rw [smul_pow, ← smul_assoc, Algebra.smul_def (R := ℚ) (A := A)]

theorem map_truncatedExp (f : A →+* B) (N : ℕ) (D : Matrix ι ι A) (z : A) :
    (truncatedExp N D z).map f = truncatedExp N (D.map f) (f z) := by
  ext i j
  simp [truncatedExp, Matrix.sum_apply, ← Matrix.map_pow]

@[simp] theorem truncatedExp_zero (N : ℕ) (D : Matrix ι ι A) :
    truncatedExp N D 0 = 1 := by
  rw [truncatedExp, Finset.sum_range_succ']
  simp

theorem truncatedExp_neg_mul (N : ℕ) (D : Matrix ι ι A) (z : A)
    (hD : D ^ (N + 2) = 0) : truncatedExp N D (-z) * truncatedExp N D z = 1 := by
  have hnil : IsNilpotent (z • D) := ⟨N + 2, by rw [smul_pow, hD, smul_zero]⟩
  simpa only [truncatedExp_eq_exp _ _ _ hD, neg_smul] using hnil.exp_neg_mul_exp_self

variable (D : ι → Matrix ι ι A) (N : ι → ℕ)

/-- The factors are applied in the order specified by the list, with its first
factor outermost. The coordinates `z` can lie in any scalar extension. -/
def product (z : ι → A) (roots : List ι) (v : ι → A) : ι → A :=
  roots.foldr (fun i w => truncatedExp (N i) (D i) (z i) *ᵥ w) v

theorem map_product (f : A →+* B) (z : ι → A) (roots : List ι) (v : ι → A) :
    f ∘ product D N z roots v = product (fun i => (D i).map f) N (f ∘ z) roots (f ∘ v) := by
  induction roots with
  | nil => rfl
  | cons i roots ih =>
      funext j
      simp only [product, Function.comp_apply, List.foldr_cons] at ih ⊢
      rw [f.map_mulVec, map_truncatedExp]
      exact congrArg (fun w => (truncatedExp (N i) ((D i).map f) (f (z i)) *ᵥ w) j) ih

variable {D N}

omit [Fintype ι] [DecidableEq ι] [Algebra ℚ A] in
private theorem coeff_zero_X_pow_mul (i : ι) (p : MvPolynomial ι A) {n : ℕ} (hn : 0 < n) :
    (X i ^ n * p).coeff 0 = 0 := by
  rw [X_pow_eq_monomial, coeff_monomial_mul']
  simp [hn.ne']

omit [Fintype ι] [Algebra ℚ A] in
private theorem coeff_single_X_pow_mul (i j : ι) (p : MvPolynomial ι A)
    {n : ℕ} (hn : 1 < n) : (X i ^ n * p).coeff (Finsupp.single j 1) = 0 := by
  rw [X_pow_eq_monomial, coeff_monomial_mul']
  simp only [Finsupp.single_le_iff]
  by_cases h : j = i
  · simp [h, not_le.mpr hn]
  · simp [Ne.symm h, Nat.ne_of_gt (by omega : 0 < n)]

private theorem coeff_truncatedExp_mulVec (i : ι) (M : Matrix ι ι A) (n : ℕ)
    (v : ι → MvPolynomial ι A) (j : ι) (d : ι →₀ ℕ) :
    ((truncatedExp n (M.map C) (X i) *ᵥ v) j).coeff d =
      ∑ m ∈ Finset.range (n + 2), algebraMap ℚ A (m.factorial : ℚ)⁻¹ *
        (X i ^ m * ((M ^ m).map C *ᵥ v) j).coeff d := by
  simp only [truncatedExp, Matrix.sum_mulVec, Finset.sum_apply, Matrix.smul_mulVec,
    Matrix.map_pow, Pi.smul_apply, smul_eq_mul, coeff_sum]
  congr 1
  funext m
  rw [← C.map_rat_algebraMap, mul_assoc, coeff_C_mul]

private theorem coeff_zero_step (i : ι) (M : Matrix ι ι A) (n : ℕ)
    (v : ι → MvPolynomial ι A) (j : ι) :
    ((truncatedExp n (M.map C) (X i) *ᵥ v) j).coeff 0 = (v j).coeff 0 := by
  rw [coeff_truncatedExp_mulVec, Finset.sum_range_succ']
  have hOne : (1 : Matrix ι ι A).map (C : A →+* MvPolynomial ι A) = 1 :=
    (C : A →+* MvPolynomial ι A).mapMatrix.map_one
  simp [coeff_zero_X_pow_mul, hOne]

private theorem coeff_single_step (i k : ι) (M : Matrix ι ι A) (n : ℕ)
    (v : ι → MvPolynomial ι A) (j : ι) :
    ((truncatedExp n (M.map C) (X i) *ᵥ v) j).coeff (Finsupp.single k 1) =
      (v j).coeff (Finsupp.single k 1) + if i = k then (M *ᵥ fun l => (v l).coeff 0) j else 0 := by
  rw [coeff_truncatedExp_mulVec, Finset.sum_range_succ', Finset.sum_range_succ']
  have hOne : (1 : Matrix ι ι A).map (C : A →+* MvPolynomial ι A) = 1 :=
    (C : A →+* MvPolynomial ι A).mapMatrix.map_one
  have hconst : (((M.map C) *ᵥ v) j).coeff 0 = (M *ᵥ fun l => (v l).coeff 0) j := by
    simp [Matrix.mulVec, dotProduct, coeff_C_mul]
  by_cases hik : i = k
  · subst k
    simp [coeff_single_X_pow_mul, coeff_X_mul', hconst, Finsupp.support_single, hOne, add_comm]
  · simp [coeff_single_X_pow_mul, coeff_X_mul', Finsupp.support_single, hOne, hik]

/-- The coordinates before conjugation translate the base point in every
direction outside the list. Choosing all root directions gives the Cartan
chart. Omitting two opposite roots gives a chart with a rank-one slice. -/
def slice (roots : List ι) (h : ι → A) (z : ι → A) : ι → A :=
  fun j => h j + if j ∈ roots then 0 else z j

/-- Polynomial coordinates for the ordered exponential chart. -/
def chart (D : ι → Matrix ι ι A) (N : ι → ℕ) (roots : List ι) (h : ι → A) :
    ι → MvPolynomial ι A :=
  product (fun i => (D i).map C) N X roots (slice roots (C ∘ h) X)

theorem eval₂_chart (f : A →+* B) (z : ι → B) (D : ι → Matrix ι ι A) (N : ι → ℕ)
    (roots : List ι) (h : ι → A) :
    (fun j => (chart D N roots h j).eval₂ f z) =
      product (fun i => (D i).map f) N z roots (slice roots (f ∘ h) z) := by
  unfold chart
  change (eval₂Hom f z) ∘ _ = _
  rw [map_product]
  congr 1
  · funext i j k
    simp
  · funext j
    simp
  · funext j
    by_cases hj : j ∈ roots <;> simp [slice, hj]

private theorem coeff_zero_product (roots : List ι) (v : ι → MvPolynomial ι A) (j : ι) :
    (product (fun i => (D i).map C) N X roots v j).coeff 0 = (v j).coeff 0 := by
  induction roots with
  | nil => rfl
  | cons i roots ih =>
    exact (coeff_zero_step i (D i) (N i) _ j).trans ih

private theorem coeff_single_product (roots : List ι) (hr : roots.Nodup)
    (v : ι → MvPolynomial ι A) (k j : ι) :
    (product (fun i => (D i).map C) N X roots v j).coeff (Finsupp.single k 1) =
      (v j).coeff (Finsupp.single k 1) +
        if k ∈ roots then (D k *ᵥ fun l => (v l).coeff 0) j else 0 := by
  induction roots with
  | nil => simp [product]
  | cons i roots ih =>
    have hki := List.nodup_cons.mp hr
    simp only [product, List.foldr_cons]
    change ((_ *ᵥ product (fun i => (D i).map C) N X roots v) j).coeff (Finsupp.single k 1) = _
    rw [coeff_single_step, ih hki.2]
    simp_rw [coeff_zero_product]
    by_cases h : i = k
    · subst k
      simp [hki.1]
    · simp [h, Ne.symm h]

@[simp] theorem coeff_zero_chart (roots : List ι) (h : ι → A) (j : ι) :
    (chart D N roots h j).coeff 0 = h j := by
  rw [chart, coeff_zero_product]
  by_cases hj : j ∈ roots <;> simp [slice, hj]

/-- The linear column indexed by a conjugation direction is its infinitesimal
action on the base point. Every other linear column is unchanged by the
conjugations to first order. -/
theorem coeff_single_chart (roots : List ι) (hr : roots.Nodup) (h : ι → A) (k j : ι) :
    (chart D N roots h j).coeff (Finsupp.single k 1) =
      if k ∈ roots then (D k *ᵥ h) j else if j = k then 1 else 0 := by
  rw [chart, coeff_single_product roots hr]
  have hconst : (fun l => (slice roots (C ∘ h) X l).coeff 0) = h := by
    funext l
    by_cases hl : l ∈ roots <;> simp [slice, hl]
  rw [hconst]
  have hne : (0 : ι →₀ ℕ) ≠ Finsupp.single k 1 :=
    (Finsupp.single_ne_zero.mpr one_ne_zero).symm
  by_cases hkj : j = k
  · subst j
    by_cases hk : k ∈ roots <;> simp [slice, hk, coeff_X, hne]
  · by_cases hk : k ∈ roots <;> by_cases hj : j ∈ roots <;>
      simp [slice, hk, hj, coeff_X, hkj, hne, Finsupp.single_eq_single_iff]

/-- A chart with unit diagonal linear columns has a unique inverse on formal
arcs. The same criterion applies when the list omits some root directions. -/
theorem existsUnique_chart (roots : List ι) (hr : roots.Nodup)
    (h : ι → A) (w : ι → Aˣ)
    (hroot : ∀ i ∈ roots, ∀ j, (D i *ᵥ h) j = if j = i then (w i : A) else 0)
    (y : ι → PowerSeries A) (hy : ∀ j, PowerSeries.coeff 0 (y j) = h j) :
    ∃! a : ι → PowerSeries A, (∀ i, PowerSeries.coeff 0 (a i) = 0) ∧
      ∀ j, (chart D N roots h j).eval₂ PowerSeries.C a = y j := by
  let diagonal (i : ι) : Aˣ := if i ∈ roots then w i else 1
  let linear : (ι → A) ≃ₗ[A] (ι → A) :=
    LinearEquiv.piCongrRight fun i => LinearEquiv.smulOfUnit (diagonal i)
  apply existsUnique_eval₂_powerSeries_eq _ linear
  · intro x j
    simp_rw [coeff_single_chart roots hr h]
    have he (i : ι) : (if i ∈ roots then (D i *ᵥ h) j else if j = i then 1 else 0) * x i =
        if j = i then (diagonal i : A) * x i else 0 := by
      by_cases hi : i ∈ roots
      · rw [ite_eq_left hi, hroot i hi]
        split_ifs <;> simp [diagonal, *]
      · simp [diagonal, hi, apply_ite (· * x i)]
    simp_rw [he, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    change diagonal j • x j = _
    rfl
  · simpa only [coeff_zero_chart] using hy

/-- An inverse chart gives formal parameters of zero constant term whose
ordered exponentials carry the translated slice to the given arc. -/
def Solves (D : ι → Matrix ι ι A) (N : ι → ℕ) (roots : List ι)
    (h : ι → A) (y z : ι → PowerSeries A) : Prop :=
  (∀ i, PowerSeries.constantCoeff (z i) = 0) ∧
    product (fun i => (D i).map PowerSeries.C) N z roots
      (slice roots (PowerSeries.C ∘ h) z) = y

/-- The chart written as a product of formal exponentials is invertible
under the same unit condition as its polynomial coordinates. -/
theorem existsUnique_solves (roots : List ι) (hr : roots.Nodup)
    (h : ι → A) (w : ι → Aˣ)
    (hroot : ∀ i ∈ roots, ∀ j, (D i *ᵥ h) j = if j = i then (w i : A) else 0)
    (y : ι → PowerSeries A) (hy : ∀ j, PowerSeries.constantCoeff (y j) = h j) :
    ∃! z, Solves D N roots h y z := by
  have he (z : ι → PowerSeries A) :=
    eval₂_chart PowerSeries.C z D N roots h
  simpa only [Solves, ← he, funext_iff, PowerSeries.coeff_zero_eq_constantCoeff_apply] using
    (existsUnique_chart (D := D) (N := N) roots hr h w hroot y
      (fun j => (PowerSeries.coeff_zero_eq_constantCoeff_apply (y j)).trans (hy j)))

omit [Fintype ι] [Algebra ℚ A] [Algebra ℚ B] in
theorem map_slice (f : A →+* B) (roots : List ι) (h z : ι → A) :
    f ∘ slice roots h z = slice roots (f ∘ h) (f ∘ z) := by
  funext i
  by_cases hi : i ∈ roots <;> simp [slice, hi]

/-- Chart inversion commutes with maps of series that respect the constants
and preserve zero constant term. -/
theorem Solves.map {roots : List ι} {h : ι → A} {y z : ι → PowerSeries A}
    (hz : Solves D N roots h y z)
    (f : A →+* B) (ψ : PowerSeries A →+* PowerSeries B)
    (hC : ∀ c, ψ (PowerSeries.C c) = PowerSeries.C (f c))
    (h0 : ∀ q, PowerSeries.constantCoeff q = 0 → PowerSeries.constantCoeff (ψ q) = 0) :
    Solves (fun i => (D i).map f) N roots (f ∘ h) (ψ ∘ y) (ψ ∘ z) := by
  refine ⟨fun i => h0 _ (hz.1 i), ?_⟩
  have hm (i : ι) : ((D i).map PowerSeries.C).map ψ =
      ((D i).map f).map PowerSeries.C := by
    apply Matrix.ext
    intro j k
    exact hC _
  have hc : ψ ∘ (PowerSeries.C ∘ h) = PowerSeries.C ∘ (f ∘ h) :=
    funext fun _ => hC _
  rw [← hz.2, map_product, map_slice, hc]
  simp only [hm]

theorem product_congr_parameters (roots : List ι) (z z' v : ι → A)
    (h : ∀ i ∈ roots, z i = z' i) :
    product D N z roots v = product D N z' roots v := by
  induction roots with
  | nil => rfl
  | cons i roots ih =>
    change truncatedExp (N i) (D i) (z i) *ᵥ product D N z roots v =
      truncatedExp (N i) (D i) (z' i) *ᵥ product D N z' roots v
    rw [h i (List.mem_cons_self ..), ih (fun j hj => h j (List.mem_cons_of_mem _ hj))]

theorem product_smul (roots : List ι) (z v : ι → A) (a : A) :
    product D N z roots (a • v) = a • product D N z roots v := by
  induction roots with
  | nil => rfl
  | cons i roots ih =>
    change truncatedExp (N i) (D i) (z i) *ᵥ product D N z roots (a • v) =
      a • (truncatedExp (N i) (D i) (z i) *ᵥ product D N z roots v)
    rw [ih, Matrix.mulVec_smul]

/-- Scaling the base and the slice coordinates outside the exponential list
scales the arc by the same scalar. -/
theorem Solves.smul {roots : List ι} {h : ι → A} {y z : ι → PowerSeries A}
    (hz : Solves D N roots h y z) (a : A) :
    Solves D N roots (a • h) (PowerSeries.C a • y)
      (fun i => if i ∈ roots then z i else PowerSeries.C a * z i) := by
  let z' (i : ι) := if i ∈ roots then z i else PowerSeries.C a * z i
  have hs : slice roots (PowerSeries.C ∘ (a • h)) z' =
      PowerSeries.C a • slice roots (PowerSeries.C ∘ h) z := by
    funext i
    by_cases hi : i ∈ roots <;>
      simp [slice, z', hi, smul_eq_mul, mul_add]
  refine ⟨fun i => ?_, ?_⟩
  · by_cases hi : i ∈ roots <;> simp [hi, hz.1 i]
  · change product _ N z' roots _ = _
    rw [hs, product_smul, product_congr_parameters roots z' z _
      (fun i hi => ite_eq_left hi), hz.2]

/-- The product of formal exponentials is the identity on the constant
coefficient when their parameters have zero constant coefficient. -/
theorem constantCoeff_product
    (D : ι → Matrix ι ι (PowerSeries A)) (N : ι → ℕ) (z : ι → PowerSeries A)
    (roots : List ι) (v : ι → PowerSeries A)
    (hz : ∀ i ∈ roots, PowerSeries.constantCoeff (z i) = 0) (j : ι) :
    PowerSeries.constantCoeff (product D N z roots v j) = PowerSeries.constantCoeff (v j) := by
  induction roots with
  | nil => rfl
  | cons i roots ih =>
    simp only [product, List.foldr_cons]
    rw [RingHom.map_mulVec, map_truncatedExp,
      hz i (List.mem_cons_self ..), truncatedExp_zero, Matrix.one_mulVec]
    exact ih fun k hk => hz k (List.mem_cons_of_mem _ hk)

omit [Algebra ℚ A] in
/-- Diagonal adjoint operators intertwined by a formal change of basis
congruent to the identity have the same eigenvalue in each direction. -/
theorem eq_of_diagonal_intertwining
    (a b : ι → PowerSeries A) (P : Matrix ι ι (PowerSeries A))
    (hP : ∀ i, PowerSeries.constantCoeff (P i i) = 1)
    (h : Matrix.diagonal a * P = P * Matrix.diagonal b) : a = b := by
  funext i
  have hi : IsUnit (P i i) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hP i]; exact isUnit_one)
  have he := congrArg (fun (M : Matrix ι ι (PowerSeries A)) => M i i) h
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at he
  exact hi.mul_right_cancel (he.trans (mul_comm _ _))

end Langlands.Algebra.HarishChandra.RootExponentialChart
