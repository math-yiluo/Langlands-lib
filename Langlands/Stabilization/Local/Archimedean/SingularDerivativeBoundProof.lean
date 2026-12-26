import Langlands.Stabilization.Local.Archimedean.SingularDerivativeBound
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! # Proof of the uniform bound from derivative bounds with a singular factor

This module proves `SingularDerivativeBoundStatement`, the Lemma of Mœglin–Waldspurger IX.8.1
(Arthur, *Parabolic transfer for real groups*, Lemma 6.2), as
`Langlands.Stabilization.Local.Archimedean.singularDerivativeBound`.

The proof joins a point `v` of `B ∩ V_reg` to a fixed point `w` of the same chamber by the
segment `γ(t) = w + t (v - w)` and applies the mean value inequality to the Taylor sum
`G(t) = ∑_{j ≤ kq} (1 - t)ʲ / j! · (∂_{v-w})ʲ Dφ(γ(t))`, whose derivative is
`(1 - t)^{kq} / (kq)! · (∂_{v-w})^{kq+1} Dφ(γ(t))`. The singular factor `(1 - t)^{-kq}` of the
hypothesis cancels against `(1 - t)^{kq}`. The helper results live in the namespace
`Langlands.Stabilization.Local.Archimedean.SingularDerivativeBoundProof`:

* `partial_monomial`: on an open set where `φ` is smooth,
  `∂ᵢ (∂^m φ) = ∂^{m + eᵢ} φ`, from the symmetry of second derivatives;
* `fderiv_constantCoefficientOperator`: the derivative of `D(∂)φ` in the direction `u` is
  `((∑ᵢ uᵢ Xᵢ) D)(∂)φ`;
* `norm_dirPoly_pow_le`: the expansion of `(∑ᵢ uᵢ Xᵢ)ʲ D` over words in the variables;
* `hasDerivAt_taylorSum`: the telescoping derivative of the Taylor sum;
* `segment_estimate`: the bound at `v` in terms of a point `w` of the same chamber.
-/

noncomputable section

set_option autoImplicit false

open scoped ContDiff
open Set

namespace Langlands.Stabilization.Local.Archimedean.SingularDerivativeBoundProof

variable {n : ℕ}

section Partial

variable {U : Set (EuclideanSpace ℝ (Fin n))}

/-- Partial derivatives at points of an open set depend only on the function on that set. -/
theorem partial_eqOn (hU : IsOpen U) {f g : EuclideanSpace ℝ (Fin n) → ℂ} (h : EqOn f g U)
    (j : Fin n) : EqOn (euclideanPartial j f) (euclideanPartial j g) U := by
  intro x hx
  have : f =ᶠ[nhds x] g := Filter.eventuallyEq_of_mem (hU.mem_nhds hx) h
  simp only [euclideanPartial, this.fderiv_eq]

/-- Partial derivatives of functions smooth on an open set are smooth there. -/
theorem contDiffOn_partial (hU : IsOpen U) {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : ContDiffOn ℝ ∞ f U) (j : Fin n) : ContDiffOn ℝ ∞ (euclideanPartial j f) U := by
  have h1 : ContDiffOn ℝ ∞ (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by simp)
  exact h1.clm_apply contDiffOn_const

/-- Partial derivatives of a function smooth on an open set commute there. -/
theorem partial_comm (hU : IsOpen U) {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : ContDiffOn ℝ ∞ f U) (i j : Fin n) :
    EqOn (euclideanPartial i (euclideanPartial j f)) (euclideanPartial j (euclideanPartial i f))
      U := by
  intro x hx
  have hfx : ContDiffAt ℝ ∞ f x := hf.contDiffAt (hU.mem_nhds hx)
  have hsymm := hfx.isSymmSndFDerivAt (by simp)
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hfx.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have key : ∀ a b : Fin n, euclideanPartial a (euclideanPartial b f) x =
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) := by
    intro a b
    have := hd.hasFDerivAt.clm_apply (hasFDerivAt_const (EuclideanSpace.single b (1:ℝ)) x)
    change fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single b 1)) x
      (EuclideanSpace.single a 1) = _
    rw [this.fderiv]
    simp
  rw [key, key, hsymm]

/-- Iterated partial derivatives on an open set depend only on the function on that set. -/
theorem iterate_partial_eqOn (hU : IsOpen U) {f g : EuclideanSpace ℝ (Fin n) → ℂ}
    (h : EqOn f g U) (j : Fin n) (a : ℕ) :
    EqOn ((euclideanPartial j)^[a] f) ((euclideanPartial j)^[a] g) U := by
  induction a with
  | zero => simpa using h
  | succ a ih =>
    simp only [Function.iterate_succ_apply']
    exact partial_eqOn hU ih j

/-- Iterated partial derivatives of a smooth function are smooth. -/
theorem contDiffOn_iterate_partial (hU : IsOpen U) {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : ContDiffOn ℝ ∞ f U) (j : Fin n) (a : ℕ) :
    ContDiffOn ℝ ∞ ((euclideanPartial j)^[a] f) U := by
  induction a with
  | zero => simpa using hf
  | succ a ih =>
    rw [Function.iterate_succ_apply']
    exact contDiffOn_partial hU ih j

/-- `∂ᵢ` commutes with the powers of `∂ⱼ` on functions smooth on an open set. -/
theorem partial_iterate_comm (hU : IsOpen U) {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : ContDiffOn ℝ ∞ f U) (i j : Fin n) (a : ℕ) :
    EqOn (euclideanPartial i ((euclideanPartial j)^[a] f))
      ((euclideanPartial j)^[a] (euclideanPartial i f)) U := by
  induction a with
  | zero => intro x _; rfl
  | succ a ih =>
    intro x hx
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    rw [partial_comm hU (contDiffOn_iterate_partial hU hf j a) i j hx]
    exact partial_eqOn hU ih j hx

/-- The operator `∏_{j ∈ L} (∂/∂xⱼ)^{mⱼ}`, applied in the order of the list `L`. -/
def foldPartial (L : List (Fin n)) (m : Fin n →₀ ℕ) (f : EuclideanSpace ℝ (Fin n) → ℂ) :
    EuclideanSpace ℝ (Fin n) → ℂ :=
  L.foldr (fun j ψ => (euclideanPartial j)^[m j] ψ) f

theorem foldPartial_cons (j : Fin n) (L : List (Fin n)) (m : Fin n →₀ ℕ)
    (f : EuclideanSpace ℝ (Fin n) → ℂ) :
    foldPartial (j :: L) m f = (euclideanPartial j)^[m j] (foldPartial L m f) := rfl

/-- `foldPartial` preserves smoothness on an open set. -/
theorem contDiffOn_foldPartial (hU : IsOpen U) {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : ContDiffOn ℝ ∞ f U) (L : List (Fin n)) (m : Fin n →₀ ℕ) :
    ContDiffOn ℝ ∞ (foldPartial L m f) U := by
  induction L with
  | nil => exact hf
  | cons j L ih =>
    rw [foldPartial_cons]
    exact contDiffOn_iterate_partial hU ih j _

/-- `foldPartial L m` only depends on the exponents `m j` for `j ∈ L`. -/
theorem foldPartial_congr (L : List (Fin n)) {m m' : Fin n →₀ ℕ} (h : ∀ j ∈ L, m j = m' j)
    (f : EuclideanSpace ℝ (Fin n) → ℂ) : foldPartial L m f = foldPartial L m' f := by
  induction L with
  | nil => rfl
  | cons j L ih =>
    rw [foldPartial_cons, foldPartial_cons, h j List.mem_cons_self,
      ih fun j' hj' => h j' (List.mem_cons_of_mem _ hj')]

/-- Applying `∂ᵢ` to `foldPartial L m φ`, for `i` occurring once in `L`, raises the exponent of
`i` by one. -/
theorem partial_foldPartial (hU : IsOpen U) {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : ContDiffOn ℝ ∞ f U) (i : Fin n) :
    ∀ (L : List (Fin n)), L.Nodup → i ∈ L → ∀ m : Fin n →₀ ℕ,
      EqOn (euclideanPartial i (foldPartial L m f))
        (foldPartial L (m + Finsupp.single i 1) f) U
  | [], _, hi, _ => by simp at hi
  | j :: L, hnd, hi, m => by
    rw [List.nodup_cons] at hnd
    by_cases hij : i = j
    · subst hij
      intro x _
      have hcong : foldPartial L (m + Finsupp.single i 1) f = foldPartial L m f := by
        apply foldPartial_congr
        intro j' hj'
        have : i ≠ j' := fun h => hnd.1 (h ▸ hj')
        simp [this]
      simp only [foldPartial_cons, hcong, Finsupp.add_apply, Finsupp.single_eq_same,
        Function.iterate_succ_apply']
    · have hiL : i ∈ L := by simpa [hij] using hi
      intro x hx
      simp only [foldPartial_cons]
      rw [partial_iterate_comm hU (contDiffOn_foldPartial hU hf L m) i j (m j) hx]
      rw [iterate_partial_eqOn hU (partial_foldPartial hU hf i L hnd.2 hiL m) j (m j) hx]
      have : (m + Finsupp.single i 1 : Fin n →₀ ℕ) j = m j := by
        simp [hij]
      rw [this]

/-- Monomial operators preserve smoothness on an open set. -/
theorem contDiffOn_monomial (hU : IsOpen U) {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : ContDiffOn ℝ ∞ f U) (m : Fin n →₀ ℕ) :
    ContDiffOn ℝ ∞ (euclideanMonomialOperator m f) U :=
  contDiffOn_foldPartial hU hf _ m

/-- On an open set where `φ` is smooth, `∂ᵢ (∂^m φ) = ∂^{m + eᵢ} φ`. -/
theorem partial_monomial (hU : IsOpen U) {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : ContDiffOn ℝ ∞ f U) (i : Fin n) (m : Fin n →₀ ℕ) :
    EqOn (euclideanPartial i (euclideanMonomialOperator m f))
      (euclideanMonomialOperator (m + Finsupp.single i 1) f) U :=
  partial_foldPartial hU hf i _ (List.nodup_finRange n) (List.mem_finRange i) m

end Partial

section Functional

/-- Evaluation of `D ↦ D(∂)φ(x)` as a `ℂ`-linear functional on polynomials. -/
def evalOp (φ : EuclideanSpace ℝ (Fin n) → ℂ) (x : EuclideanSpace ℝ (Fin n)) :
    MvPolynomial (Fin n) ℂ →ₗ[ℂ] ℂ :=
  (Finsupp.linearCombination ℂ (fun m => euclideanMonomialOperator m φ x)).comp
    (AddMonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap

/-- `evalOp φ x D` is `constantCoefficientOperator D φ x`. -/
theorem evalOp_apply (φ : EuclideanSpace ℝ (Fin n) → ℂ) (x : EuclideanSpace ℝ (Fin n))
    (P : MvPolynomial (Fin n) ℂ) : evalOp φ x P = constantCoefficientOperator P φ x := by
  simp [evalOp, constantCoefficientOperator, Finsupp.linearCombination_apply, Finsupp.sum,
    MvPolynomial.support, mul_comm]

/-- The value of `(P Xᵢ)(∂)φ(x)` as a sum over the support of `P`. -/
theorem evalOp_mul_X (φ : EuclideanSpace ℝ (Fin n) → ℂ) (x : EuclideanSpace ℝ (Fin n))
    (P : MvPolynomial (Fin n) ℂ) (i : Fin n) :
    evalOp φ x (P * MvPolynomial.X i) =
      ∑ m ∈ P.support, P.coeff m * euclideanMonomialOperator (m + Finsupp.single i 1) φ x := by
  rw [evalOp_apply, constantCoefficientOperator]
  simp only [MvPolynomial.support_mul_X, Finset.sum_map, addRightEmbedding_apply,
    MvPolynomial.coeff_mul_X]

end Functional

section Direction

variable {U : Set (EuclideanSpace ℝ (Fin n))}

/-- Multiplication by the linear polynomial `∑ᵢ uᵢ Xᵢ`, the symbol of the directional
derivative `∂_u`. -/
def dirPoly (u : EuclideanSpace ℝ (Fin n)) :
    MvPolynomial (Fin n) ℂ →ₗ[ℂ] MvPolynomial (Fin n) ℂ :=
  ∑ i, ((u i : ℝ) : ℂ) • LinearMap.mulRight ℂ (MvPolynomial.X i)

/-- `dirPoly u P = ∑ᵢ uᵢ • (P Xᵢ)`. -/
theorem dirPoly_apply (u : EuclideanSpace ℝ (Fin n)) (P : MvPolynomial (Fin n) ℂ) :
    dirPoly u P = ∑ i, ((u i : ℝ) : ℂ) • (P * MvPolynomial.X i) := by
  simp [dirPoly]

/-- Constant-coefficient operators preserve smoothness on an open set. -/
theorem contDiffOn_constantCoefficientOperator (hU : IsOpen U)
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hf : ContDiffOn ℝ ∞ φ U) (P : MvPolynomial (Fin n) ℂ) :
    ContDiffOn ℝ ∞ (constantCoefficientOperator P φ) U := by
  unfold constantCoefficientOperator
  exact ContDiffOn.sum fun m _ => contDiffOn_const.mul (contDiffOn_monomial hU hf m)

/-- The expansion of a vector of `ℝⁿ` in the standard basis. -/
theorem eq_sum_single (u : EuclideanSpace ℝ (Fin n)) :
    u = ∑ i, u i • EuclideanSpace.single i (1 : ℝ) := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr u]
  simp [EuclideanSpace.basisFun_apply]

/-- The derivative of `D(∂)φ` in the direction `u`, at a point of an open set where `φ` is
smooth, is `((∑ᵢ uᵢ Xᵢ) D)(∂)φ`. -/
theorem fderiv_constantCoefficientOperator (hU : IsOpen U)
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hf : ContDiffOn ℝ ∞ φ U)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (u : EuclideanSpace ℝ (Fin n))
    (P : MvPolynomial (Fin n) ℂ) :
    fderiv ℝ (constantCoefficientOperator P φ) x u = evalOp φ x (dirPoly u P) := by
  have hT : ∀ m, HasFDerivAt (euclideanMonomialOperator m φ)
      (fderiv ℝ (euclideanMonomialOperator m φ) x) x := fun m =>
    (((contDiffOn_monomial hU hf m).contDiffAt (hU.mem_nhds hx)).differentiableAt
      (by simp)).hasFDerivAt
  have hD : HasFDerivAt (constantCoefficientOperator P φ)
      (∑ m ∈ P.support, P.coeff m • fderiv ℝ (euclideanMonomialOperator m φ) x) x := by
    unfold constantCoefficientOperator
    exact HasFDerivAt.fun_sum fun m _ => (hT m).const_mul (P.coeff m)
  have hdir : ∀ m, fderiv ℝ (euclideanMonomialOperator m φ) x u =
      ∑ i, ((u i : ℝ) : ℂ) * euclideanMonomialOperator (m + Finsupp.single i 1) φ x := by
    intro m
    conv_lhs => rw [eq_sum_single u]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, Complex.real_smul]
    congr 1
    exact partial_monomial hU hf i m hx
  rw [hD.fderiv, dirPoly_apply, map_sum]
  simp_rw [map_smul, evalOp_mul_X, sum_apply, smul_apply, hdir, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => ?_
  ring

/-- The expansion of `(∑ᵢ uᵢ Xᵢ)ʲ P` over the words `σ : Fin j → Fin n`, bounded termwise. -/
theorem norm_dirPoly_pow_le (Λ : MvPolynomial (Fin n) ℂ →ₗ[ℂ] ℂ)
    (u : EuclideanSpace ℝ (Fin n)) (hu : ∀ i, |u i| ≤ 2) :
    ∀ (j : ℕ) (P : MvPolynomial (Fin n) ℂ), ‖Λ ((dirPoly u ^ j) P)‖ ≤
      2 ^ j * ∑ σ : Fin j → Fin n, ‖Λ (P * ∏ t, MvPolynomial.X (σ t))‖
  | 0, P => by simp
  | j + 1, P => by
    rw [pow_succ, Module.End.mul_apply, dirPoly_apply, map_sum, map_sum]
    simp_rw [map_smul]
    calc ‖∑ i, ((u i : ℝ) : ℂ) • Λ ((dirPoly u ^ j) (P * MvPolynomial.X i))‖
        ≤ ∑ i, ‖((u i : ℝ) : ℂ) • Λ ((dirPoly u ^ j) (P * MvPolynomial.X i))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ i, 2 * (2 ^ j * ∑ σ : Fin j → Fin n,
            ‖Λ (P * MvPolynomial.X i * ∏ t, MvPolynomial.X (σ t))‖) := by
          gcongr with i
          rw [norm_smul]
          gcongr
          · simpa using hu i
          · exact norm_dirPoly_pow_le Λ u hu j _
      _ = 2 ^ (j + 1) * ∑ σ : Fin (j + 1) → Fin n,
            ‖Λ (P * ∏ t, MvPolynomial.X (σ t))‖ := by
          rw [← Fintype.sum_equiv (Fin.consEquiv fun _ => Fin n) _ _ (fun _ => rfl),
            Fintype.sum_prod_type, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← mul_assoc, ← pow_succ']
          congr 1
          refine Finset.sum_congr rfl fun σ _ => ?_
          simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero,
            Fin.cons_succ, mul_assoc]

end Direction

section Taylor

/-- The derivative of the Taylor sum `∑_{j ≤ M} (1 - s)ʲ / j! • fⱼ(s)` telescopes to
`(1 - t)ᴹ / M! • f_{M+1}(t)` when each `fⱼ` has derivative `f_{j+1}`. -/
theorem hasDerivAt_taylorSum (f : ℕ → ℝ → ℂ) (t : ℝ)
    (hf : ∀ j, HasDerivAt (f j) (f (j + 1) t) t) :
    ∀ M : ℕ, HasDerivAt
      (fun s => ∑ j ∈ Finset.range (M + 1), ((1 - s) ^ j / (j.factorial : ℝ)) • f j s)
      (((1 - t) ^ M / (M.factorial : ℝ)) • f (M + 1) t) t
  | 0 => by simpa using hf 0
  | M + 1 => by
    have ih := hasDerivAt_taylorSum f t hf M
    have hc : HasDerivAt (fun s : ℝ => (1 - s) ^ (M + 1) / ((M + 1).factorial : ℝ))
        (-((1 - t) ^ M / (M.factorial : ℝ))) t := by
      have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub 1
      have h2 := (h1.pow (M + 1)).div_const ((M + 1).factorial : ℝ)
      convert h2 using 1
      rw [Nat.factorial_succ]
      push_cast
      field_simp
    have hsum := ih.add (hc.smul (hf (M + 1)))
    simp_rw [Finset.sum_range_succ _ (M + 1)]
    convert hsum using 1
    rw [neg_smul]
    abel

end Taylor

section Segment

/-- If `a` and `b` are nonzero of the same sign, every point `(1 - t) a + t b`, `0 ≤ t ≤ 1`, of
the segment between them is nonzero and at least `(1 - t) |a|` in absolute value. -/
theorem segment_sign {a b t : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : 0 < a ↔ 0 < b) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) : (1 - t) * |a| ≤ |(1 - t) * a + t * b| ∧ (1 - t) * a + t * b ≠ 0 := by
  have h1t : 0 ≤ 1 - t := sub_nonneg.2 ht1
  rcases lt_or_gt_of_ne ha with ha' | ha'
  · have hb' : b < 0 := lt_of_le_of_ne (not_lt.1 fun h => absurd (hab.2 h) (not_lt.2 ha'.le)) hb
    have h1 : (1 - t) * a + t * b < 0 := by
      nlinarith [mul_le_mul_of_nonneg_left (le_max_left a b) h1t,
        mul_le_mul_of_nonneg_left (le_max_right a b) ht0, max_lt ha' hb']
    rw [abs_of_neg ha', abs_of_neg h1]
    exact ⟨by nlinarith [mul_nonpos_of_nonneg_of_nonpos ht0 hb'.le], h1.ne⟩
  · have hb' : 0 < b := hab.1 ha'
    have h1 : 0 < (1 - t) * a + t * b := by
      nlinarith [mul_le_mul_of_nonneg_left (min_le_left a b) h1t,
        mul_le_mul_of_nonneg_left (min_le_right a b) ht0, lt_min ha' hb']
    rw [abs_of_pos ha', abs_of_pos h1]
    exact ⟨by nlinarith [mul_nonneg ht0 hb'.le], h1.ne'⟩

/-- The complement of finitely many kernels of linear forms on `ℝⁿ` is open. -/
theorem isOpen_regular {k : ℕ} (l : Fin k → Module.Dual ℝ (EuclideanSpace ℝ (Fin n))) :
    IsOpen {v : EuclideanSpace ℝ (Fin n) | ∀ i, l i v ≠ 0} := by
  have : {v : EuclideanSpace ℝ (Fin n) | ∀ i, l i v ≠ 0} = ⋂ i, {v | l i v ≠ 0} := by
    ext v; simp
  rw [this]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_ne_fun (LinearMap.continuous_of_finiteDimensional _) continuous_const

/-- The estimate along the segment from a point `w` of the same chamber as `v` to `v`: if
`2^{kq+1} ∏ᵢ |lᵢ(w)|^{-q} ≤ K`, then `|Dφ(v)|` is at most the sum of the values of `c` at the
operators `K · D ∏ₜ X_{σ(t)}` for all words `σ` of length at most `kq + 1`. -/
theorem segment_estimate {k : ℕ} (l : Fin k → Module.Dual ℝ (EuclideanSpace ℝ (Fin n)))
    (q : ℕ) (D : MvPolynomial (Fin n) ℂ) (c : MvPolynomial (Fin n) ℂ → ℝ)
    (hc : ∀ D', 0 ≤ c D') (K : ℝ) (hK : 0 < K) (φ : EuclideanSpace ℝ (Fin n) → ℂ)
    (hφ : ContDiffOn ℝ ∞ φ {v | ∀ i, l i v ≠ 0})
    (hbound : ∀ (D' : MvPolynomial (Fin n) ℂ) (v : EuclideanSpace ℝ (Fin n)),
      v ∈ Metric.closedBall 0 1 → (∀ i, l i v ≠ 0) →
      ‖constantCoefficientOperator D' φ v‖ ≤ c D' * ((∏ i, |l i v|) ^ q)⁻¹)
    (v w : EuclideanSpace ℝ (Fin n)) (hv : v ∈ Metric.closedBall 0 1) (hvU : ∀ i, l i v ≠ 0)
    (hw : w ∈ Metric.closedBall 0 1) (hwU : ∀ i, l i w ≠ 0)
    (hsign : ∀ i, 0 < l i w ↔ 0 < l i v)
    (hKw : 2 ^ (k * q + 1) * ((∏ i, |l i w|) ^ q)⁻¹ ≤ K) :
    ‖constantCoefficientOperator D φ v‖ ≤ ∑ j ∈ Finset.range (k * q + 2),
      ∑ σ : Fin j → Fin n, c (((K : ℝ) : ℂ) • (D * ∏ t, MvPolynomial.X (σ t))) := by
  set U := {v : EuclideanSpace ℝ (Fin n) | ∀ i, l i v ≠ 0} with hUdef
  have hU : IsOpen U := isOpen_regular l
  set M := k * q with hM
  set u := v - w with hu
  set γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t => w + t • u with hγ
  set Bw := ((∏ i, |l i w|) ^ q)⁻¹ with hBw
  set ρ := K⁻¹ * Bw with hρ
  set S : ℕ → ℝ := fun j =>
    ∑ σ : Fin j → Fin n, c (((K : ℝ) : ℂ) • (D * ∏ t, MvPolynomial.X (σ t))) with hS
  -- elementary facts
  have hS0 : ∀ j, 0 ≤ S j := fun j => Finset.sum_nonneg fun σ _ => hc _
  have hBw0 : 0 < (∏ i, |l i w|) ^ q :=
    pow_pos (Finset.prod_pos fun i _ => abs_pos.2 (hwU i)) q
  have hρ0 : 0 ≤ ρ := mul_nonneg (inv_nonneg.2 hK.le) (inv_nonneg.2 hBw0.le)
  have hρ1 : ∀ j ≤ M + 1, 2 ^ j * ρ ≤ 1 := by
    intro j hj
    calc 2 ^ j * ρ ≤ 2 ^ (M + 1) * ρ := by
          gcongr
          · norm_num
      _ = K⁻¹ * (2 ^ (M + 1) * Bw) := by rw [hρ]; ring
      _ ≤ K⁻¹ * K := by gcongr
      _ = 1 := inv_mul_cancel₀ hK.ne'
  have hu2 : ∀ i, |u i| ≤ 2 := by
    intro i
    calc |u i| = ‖u i‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖u‖ := PiLp.norm_apply_le u i
      _ ≤ ‖v‖ + ‖w‖ := norm_sub_le v w
      _ ≤ 1 + 1 := by
          gcongr
          · simpa using hv
          · simpa using hw
      _ = 2 := by norm_num
  have hγl : ∀ t i, l i (γ t) = (1 - t) * l i w + t * l i v := by
    intro t i
    simp only [hγ, hu, map_add, map_smul, map_sub, smul_eq_mul]
    ring
  have hγU : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ U := by
    intro t ht i
    rw [hγl]
    exact (segment_sign (hwU i) (hvU i) (hsign i) ht.1 ht.2).2
  have hγB : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Metric.closedBall 0 1 := by
    intro t ht
    exact (convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).add_smul_sub_mem hw hv ht
  have hγprod : ∀ t ∈ Ico (0 : ℝ) 1,
      ((∏ i, |l i (γ t)|) ^ q)⁻¹ ≤ ((1 - t) ^ M)⁻¹ * Bw := by
    intro t ht
    have h1t : 0 < 1 - t := sub_pos.2 ht.2
    have hle : (1 - t) ^ k * ∏ i, |l i w| ≤ ∏ i, |l i (γ t)| := by
      calc (1 - t) ^ k * ∏ i, |l i w| = ∏ i, ((1 - t) * |l i w|) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ ∏ i, |l i (γ t)| := by
            refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
            rw [hγl]
            exact (segment_sign (hwU i) (hvU i) (hsign i) ht.1 ht.2.le).1
    have hpos : 0 < (1 - t) ^ M * (∏ i, |l i w|) ^ q := mul_pos (pow_pos h1t M) hBw0
    have hle' : (1 - t) ^ M * (∏ i, |l i w|) ^ q ≤ (∏ i, |l i (γ t)|) ^ q := by
      calc (1 - t) ^ M * (∏ i, |l i w|) ^ q = ((1 - t) ^ k * ∏ i, |l i w|) ^ q := by
            rw [mul_pow, ← pow_mul]
        _ ≤ _ := pow_le_pow_left₀ (by positivity) hle q
    calc ((∏ i, |l i (γ t)|) ^ q)⁻¹ ≤ ((1 - t) ^ M * (∏ i, |l i w|) ^ q)⁻¹ :=
          inv_anti₀ hpos hle'
      _ = ((1 - t) ^ M)⁻¹ * Bw := by rw [mul_inv]
  -- the scaled hypothesis
  have hscaled : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, x ∈ U →
      ∀ Q : MvPolynomial (Fin n) ℂ, ‖evalOp φ x Q‖ ≤
        K⁻¹ * (c (((K : ℝ) : ℂ) • Q) * ((∏ i, |l i x|) ^ q)⁻¹) := by
    intro x hx hxU Q
    have h := hbound (((K : ℝ) : ℂ) • Q) x hx hxU
    rw [← evalOp_apply, map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hK.le] at h
    rw [le_inv_mul_iff₀ hK]
    exact h
  -- the functions along the segment
  set f : ℕ → ℝ → ℂ := fun j t =>
    constantCoefficientOperator ((dirPoly u ^ j) D) φ (γ t) with hf
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, ∀ j, HasDerivAt (f j) (f (j + 1) t) t := by
    intro t ht j
    have h1 : HasDerivAt γ u t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const u).const_add w
    have h2 : HasFDerivAt (constantCoefficientOperator ((dirPoly u ^ j) D) φ)
        (fderiv ℝ (constantCoefficientOperator ((dirPoly u ^ j) D) φ) (γ t)) (γ t) :=
      (((contDiffOn_constantCoefficientOperator hU hφ _).contDiffAt
        (hU.mem_nhds (hγU t ht))).differentiableAt (by simp)).hasFDerivAt
    have h3 := h2.comp_hasDerivAt t h1
    rw [fderiv_constantCoefficientOperator hU hφ (hγU t ht), evalOp_apply,
      ← Module.End.mul_apply, ← pow_succ'] at h3
    exact h3
  have hfbound : ∀ t ∈ Ico (0 : ℝ) 1, ∀ j,
      ‖f j t‖ ≤ 2 ^ j * ρ * ((1 - t) ^ M)⁻¹ * S j := by
    intro t ht j
    have htI : t ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self ht
    have hinv0 : 0 ≤ ((1 - t) ^ M)⁻¹ := inv_nonneg.2 (pow_nonneg (sub_nonneg.2 htI.2) M)
    calc ‖f j t‖ = ‖evalOp φ (γ t) ((dirPoly u ^ j) D)‖ := by rw [evalOp_apply]
      _ ≤ 2 ^ j * ∑ σ : Fin j → Fin n,
            ‖evalOp φ (γ t) (D * ∏ s, MvPolynomial.X (σ s))‖ :=
          norm_dirPoly_pow_le _ u hu2 j D
      _ ≤ 2 ^ j * ∑ σ : Fin j → Fin n,
            K⁻¹ * (c (((K : ℝ) : ℂ) • (D * ∏ s, MvPolynomial.X (σ s))) *
              (((1 - t) ^ M)⁻¹ * Bw)) := by
          gcongr with σ
          refine (hscaled _ (hγB t htI) (hγU t htI) _).trans ?_
          gcongr
          · exact hc _
          · exact hγprod t ht
      _ = 2 ^ j * ρ * ((1 - t) ^ M)⁻¹ * S j := by
          rw [hS, hρ, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun σ _ => ?_
          ring
  -- Taylor sum and the mean value inequality
  set G : ℝ → ℂ := fun s =>
    ∑ j ∈ Finset.range (M + 1), ((1 - s) ^ j / (j.factorial : ℝ)) • f j s with hG
  have hGderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt G
      (((1 - t) ^ M / (M.factorial : ℝ)) • f (M + 1) t) (Icc (0 : ℝ) 1) t :=
    fun t ht => (hasDerivAt_taylorSum f t (hderiv t ht) M).hasDerivWithinAt
  have hGbound : ∀ t ∈ Ico (0 : ℝ) 1,
      ‖((1 - t) ^ M / (M.factorial : ℝ)) • f (M + 1) t‖ ≤ S (M + 1) := by
    intro t ht
    have h1t : 0 < 1 - t := sub_pos.2 ht.2
    have hfac : (1 : ℝ) ≤ M.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 M.factorial_ne_zero
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc (1 - t) ^ M / (M.factorial : ℝ) * ‖f (M + 1) t‖
        ≤ (1 - t) ^ M / (M.factorial : ℝ) * (2 ^ (M + 1) * ρ * ((1 - t) ^ M)⁻¹ * S (M + 1)) := by
          gcongr
          exact hfbound t ht (M + 1)
      _ = (2 ^ (M + 1) * ρ * S (M + 1)) / (M.factorial : ℝ) := by
          field_simp
      _ ≤ 2 ^ (M + 1) * ρ * S (M + 1) :=
          div_le_self (mul_nonneg (by positivity) (hS0 _)) hfac
      _ ≤ S (M + 1) := mul_le_of_le_one_left (hS0 _) (hρ1 _ le_rfl)
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment_01' hGderiv hGbound
  have hG1 : G 1 = constantCoefficientOperator D φ v := by
    simp [hG, hf, hγ, hu, Finset.sum_range_succ']
  have hG0 : ‖G 0‖ ≤ ∑ j ∈ Finset.range (M + 1), S j := by
    rw [hG]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    have hjM : j ≤ M + 1 := (Finset.mem_range.1 hj).le
    have hfac : (1 : ℝ) ≤ j.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 j.factorial_ne_zero
    have h0 : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, one_pos⟩
    have hb := hfbound 0 h0 j
    simp only [sub_zero, one_pow, inv_one, mul_one] at hb
    simp only [sub_zero, one_pow]
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc 1 / (j.factorial : ℝ) * ‖f j 0‖ ≤ 1 / (j.factorial : ℝ) * (2 ^ j * ρ * S j) := by
          gcongr
      _ = (2 ^ j * ρ * S j) / (j.factorial : ℝ) := by ring
      _ ≤ 2 ^ j * ρ * S j := div_le_self (mul_nonneg (by positivity) (hS0 _)) hfac
      _ ≤ S j := mul_le_of_le_one_left (hS0 _) (hρ1 _ hjM)
  calc ‖constantCoefficientOperator D φ v‖ = ‖G 1‖ := by rw [hG1]
    _ ≤ ‖G 0‖ + ‖G 1 - G 0‖ := by
        have := norm_add_le (G 0) (G 1 - G 0)
        rwa [add_sub_cancel] at this
    _ ≤ ∑ j ∈ Finset.range (M + 1), S j + S (M + 1) := add_le_add hG0 hmvt
    _ = ∑ j ∈ Finset.range (M + 2), S j := (Finset.sum_range_succ _ _).symm

end Segment

end Langlands.Stabilization.Local.Archimedean.SingularDerivativeBoundProof

namespace Langlands.Stabilization.Local.Archimedean

open SingularDerivativeBoundProof

/-- Mœglin–Waldspurger IX.8.1, Lemma (Arthur, *Parabolic transfer for real groups*,
Lemma 6.2): constant-coefficient derivative bounds with a singular factor `∏ᵢ |lᵢ|^{-q}` on the
unit ball imply uniform bounds by finitely many values of `c`. -/
theorem singularDerivativeBound : SingularDerivativeBoundStatement := by
  intro n k l _ q D
  classical
  let pat : EuclideanSpace ℝ (Fin n) → Fin k → Bool := fun v i => decide (0 < l i v)
  let W : (Fin k → Bool) → EuclideanSpace ℝ (Fin n) := fun p =>
    if h : ∃ v, v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ∧
        (∀ i, l i v ≠ 0) ∧ pat v = p then h.choose else 0
  let B : EuclideanSpace ℝ (Fin n) → ℝ := fun x => ((∏ i, |l i x|) ^ q)⁻¹
  let K : ℝ := 2 ^ (k * q + 1) * (1 + ∑ p : Fin k → Bool, B (W p))
  refine ⟨(Finset.univ : Finset (Σ j : Fin (k * q + 2), Fin j → Fin n)).toList.map
    fun s => ((K : ℝ) : ℂ) • (D * ∏ t, MvPolynomial.X (s.2 t)), ?_⟩
  intro c hc φ hφ hbound v hv hvU
  have hex : ∃ v', v' ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ∧
      (∀ i, l i v' ≠ 0) ∧ pat v' = pat v := ⟨v, hv, hvU, rfl⟩
  have hWv : W (pat v) = hex.choose := dite_eq_left hex
  obtain ⟨hw, hwU, hpat⟩ := hex.choose_spec
  have hsign : ∀ i, 0 < l i hex.choose ↔ 0 < l i v := by
    intro i
    simpa [pat] using congr_fun hpat i
  have hB0 : ∀ x, 0 ≤ B x := fun x => by positivity
  have hK : 0 < K := by positivity
  have hKw : 2 ^ (k * q + 1) * ((∏ i, |l i hex.choose|) ^ q)⁻¹ ≤ K := by
    have h1 : B hex.choose ≤ ∑ p : Fin k → Bool, B (W p) := by
      rw [← hWv]
      exact Finset.single_le_sum (fun p _ => hB0 (W p)) (Finset.mem_univ _)
    change 2 ^ (k * q + 1) * B hex.choose ≤ 2 ^ (k * q + 1) * (1 + ∑ p : Fin k → Bool, B (W p))
    gcongr
    linarith
  refine (segment_estimate l q D c hc K hK φ hφ hbound v hex.choose hv hvU hw hwU hsign
    hKw).trans (le_of_eq ?_)
  rw [List.map_map, Finset.sum_map_toList, Fintype.sum_sigma]
  exact (Finset.sum_range fun j => ∑ σ : Fin j → Fin n,
    c (((K : ℝ) : ℂ) • (D * ∏ t, MvPolynomial.X (σ t))))

end Langlands.Stabilization.Local.Archimedean
