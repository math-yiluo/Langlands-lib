import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# Smooth triangular factorization and roots near the identity

Over a finite-dimensional real normed commutative algebra `R` (for instance the product of the
archimedean completions of a number field), every matrix `y` near the identity factors as
`y = (1 + X(y)) (1 + Z(y))` with `X(y)` upper triangular (with the diagonal) and `Z(y)` strictly
lower triangular, and `X`, `Z` are smooth near the identity (`exists_upper_lower_near_one`).
Likewise every element of `R` near `1` has an `N`-th root depending smoothly on it
(`exists_root_near_one`). Both follow from the inverse function theorem, in the form
`exists_contDiffOn_localInverse` of a local inverse smooth on a neighbourhood.
-/

set_option autoImplicit false

noncomputable section

namespace Langlands.KazhdanPatterson

open Filter Topology
open scoped ContDiff

section Inverse

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Inverse function theorem on a neighbourhood.** A smooth map whose derivative at `a` is
invertible has a local inverse defined and smooth on an open neighbourhood of `f a`. -/
theorem exists_contDiffOn_localInverse {f : E → F} (hf : ContDiff ℝ ∞ f) {f' : E ≃L[ℝ] F}
    {a : E} (hf' : HasFDerivAt f (f' : E →L[ℝ] F) a) :
    ∃ (V : Set F) (g : F → E), IsOpen V ∧ f a ∈ V ∧ g (f a) = a ∧ ContDiffOn ℝ ∞ g V ∧
      ∀ y ∈ V, f (g y) = y := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let c := hf.contDiffAt.toOpenPartialHomeomorph f hf' hn
  have hc : (c : E → F) = f := rfl
  have ha : a ∈ c.source := hf.contDiffAt.mem_toOpenPartialHomeomorph_source hf' hn
  have hfa : f a ∈ c.target := hf.contDiffAt.image_mem_toOpenPartialHomeomorph_target hf' hn
  have hfd : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  let W : Set E := fderiv ℝ f ⁻¹' Set.range ((↑) : (E ≃L[ℝ] F) → E →L[ℝ] F)
  have hWo : IsOpen W := ContinuousLinearEquiv.isOpen.preimage hfd
  have haW : a ∈ W := ⟨f', hf'.fderiv.symm⟩
  have hca : c.symm (f a) = a := by
    rw [← hc]
    exact c.left_inv ha
  refine ⟨c.target ∩ c.symm ⁻¹' W, c.symm, c.isOpen_inter_preimage_symm hWo,
    ⟨hfa, by rw [Set.mem_preimage, hca]; exact haW⟩, hca, fun y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨e, he⟩ := hy.2
    have hd : HasFDerivAt c (e : E →L[ℝ] F) (c.symm y) := by
      rw [he, hc]
      exact (hf.differentiable (by simp) _).hasFDerivAt
    exact (c.contDiffAt_symm hy.1 hd (hc ▸ hf.contDiffAt)).contDiffWithinAt
  · rw [← hc]
    exact c.right_inv hy.1

end Inverse

section Triangular

open scoped Matrix.Norms.Operator

variable {R : Type*} [NormedCommRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R] (r : ℕ)

/-- The upper triangular part of a matrix, with the diagonal. -/
def upperPart : Matrix (Fin r) (Fin r) R →L[ℝ] Matrix (Fin r) (Fin r) R :=
  ({ toFun := fun x i j => if j < i then 0 else x i j
     map_add' := fun x y => by
       funext i j
       show (if j < i then 0 else x i j + y i j) =
         (if j < i then 0 else x i j) + (if j < i then 0 else y i j)
       split_ifs <;> simp
     map_smul' := fun c x => by
       funext i j
       show (if j < i then 0 else c • x i j) = c • (if j < i then (0 : R) else x i j)
       split_ifs <;> simp } :
    Matrix (Fin r) (Fin r) R →ₗ[ℝ] Matrix (Fin r) (Fin r) R).toContinuousLinearMap

variable {r}

@[simp]
theorem upperPart_apply (x : Matrix (Fin r) (Fin r) R) (i j : Fin r) :
    upperPart r x i j = if j < i then 0 else x i j := rfl

/-- The product `(1 + X) (1 + Z)` of the upper part `X` of `A` with diagonal and its strictly
lower part `Z = A - X`. -/
def upperLowerProduct (A : Matrix (Fin r) (Fin r) R) : Matrix (Fin r) (Fin r) R :=
  (1 + upperPart r A) * (1 + (A - upperPart r A))

theorem contDiff_upperLowerProduct : ContDiff ℝ ∞ (upperLowerProduct (R := R) (r := r)) := by
  show ContDiff ℝ ∞ fun A => (1 + upperPart (R := R) r A) * (1 + (A - upperPart (R := R) r A))
  exact (contDiff_const.add (upperPart (R := R) r).contDiff).mul
    (contDiff_const.add (contDiff_id.sub (upperPart (R := R) r).contDiff))

theorem hasFDerivAt_upperLowerProduct :
    HasFDerivAt (upperLowerProduct (R := R) (r := r))
      ((ContinuousLinearEquiv.refl ℝ (Matrix (Fin r) (Fin r) R)) :
        Matrix (Fin r) (Fin r) R →L[ℝ] Matrix (Fin r) (Fin r) R) 0 := by
  have hu := ((upperPart (R := R) r).hasFDerivAt (x := 0)).const_add (1 : Matrix (Fin r) (Fin r) R)
  have hl := ((hasFDerivAt_id (0 : Matrix (Fin r) (Fin r) R)).sub
    ((upperPart (R := R) r).hasFDerivAt (x := 0))).const_add (1 : Matrix (Fin r) (Fin r) R)
  refine HasFDerivAt.congr_fderiv (f := upperLowerProduct (R := R) (r := r)) (hu.mul' hl) ?_
  refine ContinuousLinearMap.ext fun (A : Matrix (Fin r) (Fin r) R) => ?_
  simp only [map_zero, add_zero, sub_zero, one_smul, MulOpposite.op_one,
    ContinuousLinearEquiv.coe_refl]
  change (A - upperPart r A) + upperPart r A * (1 : Matrix (Fin r) (Fin r) R) = A
  simp

theorem upperLowerProduct_zero : upperLowerProduct (R := R) (r := r) 0 = 1 := by
  simp [upperLowerProduct]

/-- **Smooth triangular factorization near the identity.** Every matrix `y` near `1` is
`(1 + X y) (1 + Z y)` with `X y` upper triangular and `Z y` strictly lower triangular, and `X`, `Z`
are smooth near `1` and vanish at `1`. -/
theorem exists_upper_lower_near_one :
    ∃ (V : Set (Matrix (Fin r) (Fin r) R)) (X Z : Matrix (Fin r) (Fin r) R → Matrix (Fin r) (Fin r) R),
      IsOpen V ∧ (1 : Matrix (Fin r) (Fin r) R) ∈ V ∧ X 1 = 0 ∧ Z 1 = 0 ∧
      ContDiffOn ℝ ∞ X V ∧ ContDiffOn ℝ ∞ Z V ∧
      (∀ y i j, j < i → X y i j = 0) ∧ (∀ y i j, i ≤ j → Z y i j = 0) ∧
      ∀ y ∈ V, y = (1 + X y) * (1 + Z y) := by
  obtain ⟨V, g, hVo, h1, hg1, hgV, hfg⟩ :=
    exists_contDiffOn_localInverse (contDiff_upperLowerProduct (R := R) (r := r))
      (hasFDerivAt_upperLowerProduct (R := R) (r := r))
  rw [upperLowerProduct_zero] at h1 hg1
  refine ⟨V, fun y => upperPart r (g y), fun y => g y - upperPart r (g y), hVo, h1, ?_, ?_,
    (upperPart (R := R) r).contDiff.comp_contDiffOn hgV,
    hgV.sub ((upperPart (R := R) r).contDiff.comp_contDiffOn hgV),
    fun y i j hij => ?_, fun y i j hij => ?_, fun y hy => (hfg y hy).symm⟩
  · simp [hg1]
  · simp [hg1]
  · simp [hij]
  · simp [not_lt.mpr hij]

end Triangular

section Roots

variable {R : Type*} [NormedCommRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

/-- **Smooth roots near `1`.** For `N ≠ 0` there is a map `ρ`, smooth on a neighbourhood of `1`,
with `ρ 1 = 1` and `ρ(t)^N = t` near `1`. -/
theorem exists_root_near_one {N : ℕ} (hN : N ≠ 0) :
    ∃ (V : Set R) (ρ : R → R), IsOpen V ∧ (1 : R) ∈ V ∧ ρ 1 = 1 ∧ ContDiffOn ℝ ∞ ρ V ∧
      ∀ t ∈ V, ρ t ^ N = t := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  let f : R → R := fun s => (N : ℝ)⁻¹ • s ^ N
  have hf : ContDiff ℝ ∞ f := (contDiff_id.pow N).const_smul _
  have hd : HasFDerivAt f ((ContinuousLinearEquiv.refl ℝ R) : R →L[ℝ] R) 1 := by
    have h := (hasStrictFDerivAt_pow' (𝕜 := ℝ) (𝔸 := R) N (x := 1)).hasFDerivAt.const_smul
      (N : ℝ)⁻¹
    convert h using 1
    ext x
    simp [Finset.sum_const, Finset.card_range]
    rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hN', one_smul]
  obtain ⟨V, g, hVo, h1, hg1, hgV, hfg⟩ := exists_contDiffOn_localInverse hf hd
  have hf1 : f 1 = (N : ℝ)⁻¹ • (1 : R) := by simp [f]
  rw [hf1] at h1 hg1
  have hs : Continuous fun t : R => (N : ℝ)⁻¹ • t := continuous_const_smul _
  refine ⟨(fun t : R => (N : ℝ)⁻¹ • t) ⁻¹' V, fun t => g ((N : ℝ)⁻¹ • t), hVo.preimage hs, h1,
    hg1, hgV.comp (contDiff_const_smul _).contDiffOn fun t ht => ht, fun t ht => ?_⟩
  have h := hfg _ ht
  simp only [f] at h
  have h' := congrArg (fun x : R => (N : ℝ) • x) h
  simpa [smul_smul, hN'] using h'

end Roots

end Langlands.KazhdanPatterson
