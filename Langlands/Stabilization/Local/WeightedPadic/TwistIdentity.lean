import Langlands.Stabilization.Local.WeightedPadic.StandardIntertwining
import Langlands.Stabilization.Local.SpectralMeasureProof
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! # Continuation of operator identities on the complex twist torus -/

noncomputable section
open Classical Filter Topology

namespace Langlands.Stabilization.Local.WeightedPadic
open Spectral

universe v
variable {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}

namespace ComplexTwist

/-- Exponentiate a complex additive functional on the height lattice. -/
def ofLog (f : Λ →+ ℂ) : ComplexTwist Λ where
  toFun x := Units.mk0 (Complex.exp (f x.toAdd)) (Complex.exp_ne_zero _)
  map_one' := by ext; simp
  map_mul' x y := by ext; simp [Complex.exp_add]

private def asLinear (z : ComplexTwist Λ) : Λ →ₗ[ℤ] Additive ℂˣ :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun x => Additive.ofMul (z (Multiplicative.ofAdd x))
      map_zero' := by simp
      map_add' := by intro x y; simp }

/-- Choose logarithms on an integral basis, then extend additively. -/
theorem exists_log (h : FullLattice Λ) (z : ComplexTwist Λ) : ∃ f : Λ →+ ℂ, ofLog f = z := by
  obtain ⟨n, b, rfl⟩ := h
  let Λ₀ := (Submodule.span ℤ (Set.range b)).toAddSubgroup
  let u : Module.Basis (Fin n) ℤ Λ₀ := Module.Basis.span (b.linearIndependent.restrict_scalars' ℤ)
  let f := u.constr ℤ (fun i => Complex.log (twistValues z (u i)))
  have he : asLinear (ofLog f.toAddMonoidHom) = asLinear z := by
    apply u.ext
    intro i
    apply Additive.toMul.injective
    apply Units.ext
    change Complex.exp (f (u i)) = twistValues z (u i)
    rw [show f (u i) = Complex.log (twistValues z (u i)) from u.constr_basis ℤ _ i]
    exact Complex.exp_log (Units.ne_zero _)
  refine ⟨f.toAddMonoidHom, ?_⟩
  apply MonoidHom.ext
  intro x
  exact congrArg Additive.toMul (DFunLike.congr_fun he x.toAdd)

/-- An imaginary character in the complex family. -/
def unitary (s : RealTorus Λ) : ComplexTwist Λ where
  toFun x := Units.mk0 (phase x.toAdd s) (Complex.exp_ne_zero _)
  map_one' := by ext; simp [phase]
  map_mul' x y := by ext; simp [phase, add_mul, Complex.exp_add]

@[simp] theorem twistValues_unitary (s : RealTorus Λ) :
    twistValues (unitary s) = fun x => phase x s := rfl

/-- Pointwise convergence of character values, as used in `Continues`. -/
scoped instance topology : TopologicalSpace (ComplexTwist Λ) :=
  TopologicalSpace.induced twistValues inferInstance

/-- Complex twists can be joined through a family of twists whose value at
any given lattice point is an entire function of one variable. -/
theorem join (h : FullLattice Λ) (z w : ComplexTwist Λ) :
    ∃ γ : ℂ → ComplexTwist Λ, γ 0 = z ∧ γ 1 = w ∧ Continuous γ ∧
      ∀ x, Differentiable ℂ (fun t => twistValues (γ t) x) := by
  obtain ⟨f, hf⟩ := exists_log h (w / z)
  let γ := fun t : ℂ => z * ofLog (t • f)
  have hd (x : Λ) : Differentiable ℂ (fun t => twistValues (γ t) x) := by
    change Differentiable ℂ (fun t : ℂ => twistValues z x * Complex.exp (t * f x))
    fun_prop
  refine ⟨γ, ?_, ?_, continuous_induced_rng.mpr (continuous_pi fun x => (hd x).continuous), hd⟩
  · have hz : ofLog (0 : Λ →+ ℂ) = 1 := by ext; simp [ofLog]
    dsimp only [γ]
    rw [zero_smul, hz]
    ext x
    simp
  · dsimp only [γ]
    rw [one_smul, hf]
    ext x
    simp [mul_div_cancel]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Identity principle for functions that are holomorphic along the
one-dimensional families of characters. -/
theorem eq_zero [CompleteSpace V] (h : FullLattice Λ) {f : ComplexTwist Λ → V}
    (hd : ∀ γ : ℂ → ComplexTwist Λ, (∀ x, Differentiable ℂ (fun t => twistValues (γ t) x)) →
        Differentiable ℂ (fun t => f (γ t))) {z : ComplexTwist Λ}
    (hz : ∀ᶠ w in 𝓝 z, f w = 0) (w : ComplexTwist Λ) : f w = 0 := by
  obtain ⟨γ, h₀, h₁, hc, hγ⟩ := join h z w
  have he : (fun t => f (γ t)) =ᶠ[𝓝 (0 : ℂ)] (fun _ => (0 : V)) := by
    rw [← h₀] at hz
    exact hc.continuousAt.eventually hz
  have hh := AnalyticOnNhd.eq_of_eventuallyEq
    (show AnalyticOnNhd ℂ (fun t => f (γ t)) Set.univ from fun t _ => (hd γ hγ).analyticAt t)
    (fun _ _ => analyticAt_const) he
  rw [← h₁]
  exact congrFun hh 1

omit [Module ℝ E] in
theorem differentiable_laurent (p : Λ →₀ V) {γ : ℂ → ComplexTwist Λ}
    (hγ : ∀ x, Differentiable ℂ (fun t => twistValues (γ t) x)) :
    Differentiable ℂ (fun t => laurent p (twistValues (γ t))) := by
  unfold laurent Finsupp.sum
  apply Differentiable.fun_sum
  exact fun x _ => (hγ x).smul (differentiable_const _)

omit [Module ℝ E] in
theorem continuous_laurent (p : Λ →₀ V) : Continuous (fun z => laurent p (twistValues z)) := by
  unfold laurent Finsupp.sum
  refine continuous_finsetSum _ fun x _ => ?_
  exact ((continuous_apply x).comp (show Continuous (twistValues (Λ := Λ)) from
    continuous_induced_dom)).smul continuous_const

theorem exists_nearby (h : FullLattice Λ) (p : Λ →₀ ℂ) {w : ComplexTwist Λ}
    (hw : laurent p (twistValues w) ≠ 0) {U : Set (ComplexTwist Λ)} {z : ComplexTwist Λ}
    (hz : U ∈ 𝓝 z) : ∃ z' ∈ U, laurent p (twistValues z') ≠ 0 := by
  by_contra! hzero
  apply hw
  apply eq_zero h (f := fun t => laurent p (twistValues t))
    (fun _ hγ => differentiable_laurent p hγ) (z := z)
  exact (eventually_mem_set.mpr hz).mono hzero

end ComplexTwist

open scoped ComplexTwist
namespace IntertwinerFraction

variable {H K G L : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
  [NormedAddCommGroup K] [NormedSpace ℂ K] [NormedAddCommGroup G] [NormedSpace ℂ G]
  [NormedAddCommGroup L] [NormedSpace ℂ L] [FiniteDimensional ℂ L]

omit [FiniteDimensional ℂ L] in
private theorem fraction_eq_iff (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) (x y : L) :
    a⁻¹ • x = b⁻¹ • y ↔ b • x = a • y := by
  have h : Function.Injective (fun t : L => (a * b) • t) := smul_right_injective _ (mul_ne_zero ha hb)
  rw [← h.eq_iff]
  simp only [smul_smul]
  rw [mul_inv_cancel_right₀ hb, mul_comm a b, mul_inv_cancel_right₀ ha]

/-- A scaled inclusion intertwining the two fractions on a nonempty open
region intertwines them wherever both denominators are nonzero. -/
theorem compare_values (h : FullLattice Λ) (A : IntertwinerFraction Λ H K)
    (B : IntertwinerFraction Λ G L) (i : H →L[ℂ] G) (j : K →L[ℂ] L) (c : ℂ)
    {z : ComplexTwist Λ}
    (he : ∀ᶠ w in 𝓝 z, laurent A.den (twistValues w) ≠ 0 ∧ laurent B.den (twistValues w) ≠ 0 ∧
      ∀ x, j (A.value (twistValues w) x) = c • B.value (twistValues w) (i x))
    (w : ComplexTwist Λ) (ha : laurent A.den (twistValues w) ≠ 0)
    (hb : laurent B.den (twistValues w) ≠ 0) (x : H) :
    j (A.value (twistValues w) x) = c • B.value (twistValues w) (i x) := by
  have : CompleteSpace L := FiniteDimensional.complete ℂ L
  let f := fun t : ComplexTwist Λ =>
    laurent B.den (twistValues t) • j (laurent A.num (twistValues t) x) -
    laurent A.den (twistValues t) • (c • laurent B.num (twistValues t) (i x))
  have hj (t : ComplexTwist Λ) (ht : laurent A.den (twistValues t) ≠ 0)
      (ht' : laurent B.den (twistValues t) ≠ 0) :
      j (A.value (twistValues t) x) = c • B.value (twistValues t) (i x) ↔ f t = 0 := by
    simp only [value, smul_apply, map_smul, f, sub_eq_zero]
    rw [smul_comm c, fraction_eq_iff _ _ ht ht']
  apply (hj w ha hb).mpr
  refine ComplexTwist.eq_zero h (z := z) ?_ ?_ w
  · intro γ hγ
    have hd := fun (p : Λ →₀ ℂ) => ComplexTwist.differentiable_laurent p hγ
    exact ((hd B.den).smul (j.differentiable.comp
      ((ComplexTwist.differentiable_laurent A.num hγ).clm_apply (differentiable_const x)))).sub
        ((hd A.den).smul ((ComplexTwist.differentiable_laurent B.num hγ).clm_apply
          (differentiable_const (i x)) |>.const_smul c))
  · filter_upwards [he] with t ht
    exact (hj t ht.1 ht.2.1).mp (ht.2.2 x)

end IntertwinerFraction
end Langlands.Stabilization.Local.WeightedPadic
