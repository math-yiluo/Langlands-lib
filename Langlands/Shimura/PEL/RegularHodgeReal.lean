import Langlands.Shimura.PEL.RegularHodge

/-! # The real realization of the regular Hodge summand -/

noncomputable section

open scoped TensorProduct

namespace Langlands.Shimura.RegularHodge

variable {B : Type*} [Ring B] [Algebra ℝ B]
  (h : ℂ →ₐ[ℝ] B)

private theorem complex_I_square : h Complex.I * h Complex.I = -1 := by
  rw [← map_mul, Complex.I_mul_I, map_neg, map_one]

/-- Take the real coefficient of a vector in the complexified regular module. -/
def tensorRealPart (B : Type*) [AddCommGroup B] [Module ℝ B] : (ℂ ⊗[ℝ] B) →ₗ[ℝ] B :=
  (TensorProduct.lid ℝ B).toLinearMap.comp (TensorProduct.map Complex.reLm LinearMap.id)

@[simp] theorem tensorRealPart_tmul (z : ℂ) (b : B) :
    tensorRealPart B (z ⊗ₜ[ℝ] b) = z.re • b := rfl

private theorem exists_tensorRealImag (x : ℂ ⊗[ℝ] B) :
    ∃ a b : B, x = (1 : ℂ) ⊗ₜ[ℝ] a + Complex.I ⊗ₜ[ℝ] b := by
  induction x using TensorProduct.inductionOn with
  | tmul z b =>
    refine ⟨z.re • b, z.im • b, ?_⟩
    rw [← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul, ← TensorProduct.add_tmul]
    congr 1
    simp only [Complex.real_smul, mul_one, Complex.re_add_im]
  | add x y hx hy =>
    obtain ⟨a, b, rfl⟩ := hx
    obtain ⟨c, d, rfl⟩ := hy
    exact ⟨a + c, b + d, by simp only [TensorProduct.tmul_add]; abel⟩

/-- The \(i\)-eigensummand is realized by `a ↦ 1 ⊗ a - i ⊗ (aJ)`,
where `J = h i` acts on the right. -/
def realHodgeMap : B →ₗ[ℝ] submodule h := by
  let p : B →ₗ[ℝ] ℂ ⊗[ℝ] B :=
    TensorProduct.mk ℝ ℂ B 1 -
      (TensorProduct.mk ℝ ℂ B Complex.I).comp (LinearMap.mulRight ℝ (h Complex.I))
  refine LinearMap.codRestrict ((submodule h).restrictScalars ℝ) p ?_
  intro x
  change p x ∈ submodule h
  apply (mem_submodule_iff_I h (p x)).2
  change action h Complex.I ((1 : ℂ) ⊗ₜ[ℝ] x - Complex.I ⊗ₜ[ℝ] (x * h Complex.I)) =
    Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] x - Complex.I ⊗ₜ[ℝ] (x * h Complex.I))
  simp only [map_sub, action_tmul, smul_sub, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
    mul_assoc, complex_I_square, mul_neg, Complex.I_mul_I, TensorProduct.tmul_neg,
    TensorProduct.neg_tmul, sub_neg_eq_add]
  exact add_comm _ _

@[simp] theorem realHodgeMap_val (x : B) :
    (realHodgeMap h x : ℂ ⊗[ℝ] B) = (1 : ℂ) ⊗ₜ[ℝ] x - Complex.I ⊗ₜ[ℝ] (x * h Complex.I) :=
  rfl

@[simp] theorem tensorRealPart_realHodgeMap (x : B) :
    tensorRealPart B (realHodgeMap h x : ℂ ⊗[ℝ] B) = x := by
  simp [Complex.one_re, Complex.I_re]

private theorem realHodgeMap_bijective : Function.Bijective (realHodgeMap h) := by
  constructor
  · intro x y he
    simpa only [tensorRealPart_realHodgeMap] using
      congrArg (fun z : submodule h => tensorRealPart B z.val) he
  · intro z
    obtain ⟨a, b, hab⟩ := exists_tensorRealImag z.val
    have hz := congrArg (tensorRealPart B) ((mem_submodule_iff_I h z.val).mp z.property)
    rw [hab] at hz
    simp only [map_add, action_tmul, smul_add, TensorProduct.smul_tmul', smul_eq_mul,
      mul_one, Complex.I_mul_I, tensorRealPart_tmul, Complex.one_re, Complex.I_re, Complex.neg_re,
      one_smul, zero_smul, add_zero, zero_add, neg_smul] at hz
    refine ⟨a, Subtype.ext ?_⟩
    rw [realHodgeMap_val, hab, hz, TensorProduct.tmul_neg, sub_neg_eq_add]

/-- The real space inside a complex structure on the regular module is
the actual Hodge summand with scalars restricted to `ℝ`. -/
def realHodgeEquiv : B ≃ₗ[ℝ] submodule h :=
  LinearEquiv.ofBijective (realHodgeMap h) (realHodgeMap_bijective h)

@[simp] theorem realHodgeEquiv_apply (x : B) :
    realHodgeEquiv h x = realHodgeMap h x := rfl

theorem realHodgeEquiv_left (a x : B) :
    realHodgeEquiv h (a * x) =
      leftAction h ((1 : ℂ) ⊗ₜ[ℝ] a) (realHodgeEquiv h x) := by
  apply Subtype.ext
  simp only [realHodgeEquiv_apply, realHodgeMap_val, leftAction_apply, mul_sub,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_assoc]

theorem realHodgeEquiv_I (x : B) :
    realHodgeEquiv h (x * h Complex.I) = Complex.I • realHodgeEquiv h x := by
  apply Subtype.ext
  change (1 : ℂ) ⊗ₜ[ℝ] (x * h Complex.I) -
      Complex.I ⊗ₜ[ℝ] (x * h Complex.I * h Complex.I) =
    Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] x - Complex.I ⊗ₜ[ℝ] (x * h Complex.I))
  simp only [smul_sub, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
    mul_assoc, complex_I_square, mul_neg, Complex.I_mul_I, TensorProduct.tmul_neg,
    TensorProduct.neg_tmul, sub_neg_eq_add]
  exact add_comm _ _

/-- A complex-linear isomorphism of the two regular Hodge realizations
that intertwines the actual left action gives a right-unit conjugating
the complex structures. -/
theorem exists_conjugating_unit_of_hodgeEquiv {h₀ : ℂ →ₐ[ℝ] B}
    (f : submodule h ≃ₗ[ℂ] submodule h₀)
    (hf : ∀ a x, f (leftAction h ((1 : ℂ) ⊗ₜ[ℝ] a) x) =
      leftAction h₀ ((1 : ℂ) ⊗ₜ[ℝ] a) (f x)) :
    ∃ u : Bˣ, h Complex.I * (u : B) = (u : B) * h₀ Complex.I := by
  let e : B ≃ₗ[ℝ] B :=
    (realHodgeEquiv h).trans ((f.restrictScalars ℝ).trans (realHodgeEquiv h₀).symm)
  have he (x : B) : realHodgeEquiv h₀ (e x) = f (realHodgeEquiv h x) := by
    simp [e]
  have heL (a x : B) : e (a * x) = a * e x := by
    apply (realHodgeEquiv h₀).injective
    rw [he, realHodgeEquiv_left, hf, realHodgeEquiv_left, he]
  let u := e 1
  let v := e.symm 1
  have hm (x : B) : e x = x * u := (congrArg e (mul_one x).symm).trans (heL x 1)
  have hv : v * u = 1 := (hm v).symm.trans (e.apply_symm_apply 1)
  have huv : u * v = 1 := e.injective (by rw [hm, mul_assoc, hv, mul_one])
  refine ⟨⟨u, v, huv, hv⟩, ?_⟩
  have hj : e (1 * h Complex.I) = e 1 * h₀ Complex.I := by
    apply (realHodgeEquiv h₀).injective
    rw [he, realHodgeEquiv_I, map_smul, realHodgeEquiv_I, he]
  rw [one_mul, hm (h Complex.I)] at hj
  exact hj

end Langlands.Shimura.RegularHodge
