import Langlands.Analysis.Meromorphic.CoordinateGluing
import Langlands.Analysis.Meromorphic.IdentityTheorem
import Langlands.Global.EisensteinGenericInjectivity.MeromorphicDet
import Langlands.Global.AdelicTruncatedEisensteinPairing

/-! # Meromorphy of regularized orthant integrals with affine exponents

For finitely many nonzero complex linear forms `L_j` on a finite-dimensional complex vector space
`X` and constants `c_j`, the set where no `L_j + c_j` vanishes is open and dense in linear
coordinates, and the closed form `negativeOrthantRegularizedIntegral (L(x) + c) R` of a
regularized integral over the negative orthant is meromorphic in linear coordinates with this set
as a domain of holomorphy. -/

noncomputable section

open Set Filter Topology
open scoped Manifold

set_option autoImplicit false

namespace Langlands.Analysis.Meromorphic

open Langlands.Global (negativeOrthantRegularizedIntegral orthantFactor hasDerivAt_orthantFactor)
open Langlands.Global.EisensteinGenericInjectivity (isMeromorphicOn_prod)

section Flat

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The complement of the zero set of a nonconstant affine function is dense. -/
theorem dense_setOf_affine_ne_zero (ℓ : E →ₗ[ℂ] ℂ) (b : ℂ) (hℓ : ℓ ≠ 0) :
    Dense {x : E | ℓ x + b ≠ 0} := by
  rw [dense_iff_inter_open]
  intro V hV hVne
  obtain ⟨v, hv⟩ := hVne
  by_cases h₀ : ℓ v + b ≠ 0
  · exact ⟨v, hv, h₀⟩
  obtain ⟨w, hw⟩ : ∃ w, ℓ w ≠ 0 := by
    by_contra h
    push Not at h
    exact hℓ (LinearMap.ext h)
  let f : ℂ → E := fun t => v + t • w
  have hf : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
  have hV' : IsOpen (f ⁻¹' V) := hV.preimage hf
  have hmem : (0 : ℂ) ∈ f ⁻¹' V := by simpa [f] using hv
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hV' 0 hmem
  have hhalf : ((r / 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    linarith
  refine ⟨f ((r / 2 : ℝ) : ℂ), hball hhalf, ?_⟩
  change ℓ (v + ((r / 2 : ℝ) : ℂ) • w) + b ≠ 0
  have hv₀ : ℓ v + b = 0 := not_not.mp h₀
  have he : ℓ (v + ((r / 2 : ℝ) : ℂ) • w) + b = ((r / 2 : ℝ) : ℂ) * ℓ w := by
    rw [map_add, map_smul, smul_eq_mul, add_right_comm, hv₀, zero_add]
  rw [he]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) hw

variable [FiniteDimensional ℂ E]

/-- The set where finitely many nonconstant affine functions do not vanish is open and dense. -/
theorem isOpen_dense_setOf_affine_ne_zero {J : Type*} [Finite J] (ℓ : J → E →ₗ[ℂ] ℂ) (b : J → ℂ)
    (hℓ : ∀ j, ℓ j ≠ 0) :
    IsOpen {x : E | ∀ j, ℓ j x + b j ≠ 0} ∧ Dense {x : E | ∀ j, ℓ j x + b j ≠ 0} := by
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  let V : J → Set E := fun j => {x | ℓ j x + b j ≠ 0}
  have hV : {x : E | ∀ j, ℓ j x + b j ≠ 0} = ⋂ j, V j := by
    ext x
    simp only [V, mem_ofPred_eq, mem_iInter]
  have ho (j : J) : IsOpen (V j) :=
    isOpen_ne_fun ((ℓ j).continuous_of_finiteDimensional.add continuous_const) continuous_const
  rw [hV]
  exact ⟨isOpen_iInter_of_finite ho,
    dense_iInter_of_isOpen ho fun j => dense_setOf_affine_ne_zero (ℓ j) (b j) (hℓ j)⟩

/-- `s ↦ (−1)^m m! / (ℓ(s) + b)^{m+1}` is meromorphic with domain of holomorphy
`{ℓ + b ≠ 0}`. -/
theorem isMeromorphicOn_orthantFactor_affine (ℓ : E →ₗ[ℂ] ℂ) (b : ℂ) (hℓ : ℓ ≠ 0) (m : ℕ) :
    IsMeromorphicOn 𝓘(ℂ, E) (fun s => orthantFactor m (ℓ s + b)) {s : E | ℓ s + b ≠ 0} := by
  have hod := isOpen_dense_setOf_affine_ne_zero (fun _ : Unit => ℓ) (fun _ => b) (fun _ => hℓ)
  have hset : {x : E | ∀ _ : Unit, ℓ x + b ≠ 0} = {s : E | ℓ s + b ≠ 0} := by
    ext x
    simp
  rw [hset] at hod
  have hdiff : Differentiable ℂ fun s : E => ℓ s + b :=
    (ℓ.toContinuousLinearMap.differentiable).add_const b
  rw [isMeromorphicOn_iff]
  refine ⟨hod.1, hod.2, fun s hs => ?_, fun s₀ => ?_⟩
  · have h1 : DifferentiableAt ℂ (orthantFactor m ∘ fun s : E => ℓ s + b) s :=
      (hasDerivAt_orthantFactor hs m).differentiableAt.comp s (hdiff s)
    exact h1.differentiableWithinAt
  · obtain ⟨s₁, hs₁⟩ := hod.2.nonempty
    refine ⟨univ, isOpen_univ, isConnected_univ, mem_univ _, fun s => (ℓ s + b) ^ (m + 1),
      fun _ => (-1 : ℂ) ^ m * (m.factorial : ℂ), (hdiff.pow (m + 1)).differentiableOn,
      ⟨s₁, mem_univ _, pow_ne_zero _ hs₁⟩, differentiableOn_const _, fun s hs => ?_⟩
    have hne : (ℓ s + b) ^ (m + 1) ≠ 0 := pow_ne_zero _ hs.1
    change (ℓ s + b) ^ (m + 1) * ((-1 : ℂ) ^ m * (m.factorial : ℂ) / (ℓ s + b) ^ (m + 1)) = _
    field_simp

/-- **The regularized orthant integral with affine exponents is meromorphic.** For nonzero
linear forms `ℓ_i` and constants `b_i`, the function
`s ↦ negativeOrthantRegularizedIntegral (ℓ_i(s) + b_i)_i R` is meromorphic with domain of
holomorphy `{s | ℓ_i(s) + b_i ≠ 0 for all i}`. -/
theorem isMeromorphicOn_negativeOrthantRegularizedIntegral_affine {ι : Type*} [Fintype ι]
    (ℓ : ι → E →ₗ[ℂ] ℂ) (b : ι → ℂ) (hℓ : ∀ i, ℓ i ≠ 0) (R : MvPolynomial ι ℂ) :
    IsMeromorphicOn 𝓘(ℂ, E)
      (fun s => negativeOrthantRegularizedIntegral (fun i => ℓ i s + b i) R)
      {s : E | ∀ i, ℓ i s + b i ≠ 0} := by
  obtain ⟨hUo, hUd⟩ := isOpen_dense_setOf_affine_ne_zero ℓ b hℓ
  have hterm : ∀ k ∈ R.support, IsMeromorphicOn 𝓘(ℂ, E)
      ((fun _ : E => R.coeff k) * ∏ i, fun s : E => orthantFactor (k i) (ℓ i s + b i))
      {s : E | ∀ i, ℓ i s + b i ≠ 0} := by
    intro k _
    have hprod := isMeromorphicOn_prod (Finset.univ : Finset ι) hUo hUd
      (a := fun i (s : E) => orthantFactor (k i) (ℓ i s + b i))
      (fun i _ => (isMeromorphicOn_orthantFactor_affine (ℓ i) (b i) (hℓ i) (k i)).restrict_domain
        hUo hUd fun s hs => hs i)
    have h := (isMeromorphicOn_const (E := E) (R.coeff k)).mul hprod
    rwa [univ_inter] at h
  have hsum := IsMeromorphicOn.sum R.support hUo hUd hterm
  convert hsum using 1
  funext s
  simp only [negativeOrthantRegularizedIntegral, Finset.sum_apply, Pi.mul_apply,
    Finset.prod_apply]

end Flat

section Coordinates

variable {X : Type*} [AddCommGroup X] [Module ℂ X]

/-- The set where the affine functions `L_j + c_j` do not vanish. -/
def affineNonvanishing {J : Type*} (L : J → X →ₗ[ℂ] ℂ) (c : J → ℂ) : Set X :=
  {x | ∀ j, L j x + c j ≠ 0}

theorem mem_affineNonvanishing {J : Type*} {L : J → X →ₗ[ℂ] ℂ} {c : J → ℂ} {x : X} :
    x ∈ affineNonvanishing L c ↔ ∀ j, L j x + c j ≠ 0 :=
  Iff.rfl

/-- The nonvanishing set of finitely many nonconstant affine functions is open and dense in
linear coordinates. -/
theorem isOpenDenseInCoordinates_affineNonvanishing {J : Type*} [Finite J]
    (L : J → X →ₗ[ℂ] ℂ) (c : J → ℂ) (hL : ∀ j, L j ≠ 0) :
    IsOpenDenseInCoordinates (affineNonvanishing L c) := by
  intro n e
  have hne : ∀ j, (L j).comp e.toLinearMap ≠ 0 := by
    intro j h
    apply hL j
    ext x
    have := LinearMap.congr_fun h (e.symm x)
    simpa using this
  exact isOpen_dense_setOf_affine_ne_zero (fun j => (L j).comp e.toLinearMap) c hne

/-- A finite intersection of sets that are open and dense in linear coordinates is open and dense
in linear coordinates. -/
theorem IsOpenDenseInCoordinates.iInter {J : Type*} [Finite J] {U : J → Set X}
    (h : ∀ j, IsOpenDenseInCoordinates (U j)) : IsOpenDenseInCoordinates (⋂ j, U j) := by
  intro n e
  rw [Set.preimage_iInter]
  exact ⟨isOpen_iInter_of_finite fun j => (h j n e).1,
    dense_iInter_of_isOpen (fun j => (h j n e).1) fun j => (h j n e).2⟩

/-- **Meromorphy in linear coordinates of the regularized orthant integral.** For nonzero complex
linear forms `L_i` on a finite-dimensional complex vector space and constants `c_i`,
`x ↦ negativeOrthantRegularizedIntegral (L_i(x) + c_i)_i R` is meromorphic in linear coordinates
with domain of holomorphy `affineNonvanishing L c`. -/
theorem isMeromorphicInCoordinatesOn_negativeOrthantRegularizedIntegral [FiniteDimensional ℂ X]
    {ι : Type*} [Fintype ι] (L : ι → X →ₗ[ℂ] ℂ) (c : ι → ℂ) (hL : ∀ i, L i ≠ 0)
    (R : MvPolynomial ι ℂ) :
    IsMeromorphicInCoordinatesOn
      (fun x => negativeOrthantRegularizedIntegral (fun i => L i x + c i) R)
      (affineNonvanishing L c) := by
  refine ⟨inferInstance, fun n e => ?_⟩
  have hne : ∀ i, (L i).comp e.toLinearMap ≠ 0 := by
    intro i h
    apply hL i
    ext x
    have := LinearMap.congr_fun h (e.symm x)
    simpa using this
  exact isMeromorphicOn_negativeOrthantRegularizedIntegral_affine
    (fun i => (L i).comp e.toLinearMap) c hne R

/-- The exponential of an affine function is entire in every linear coordinate system. -/
theorem differentiable_cexp_affine_comp (L : X →ₗ[ℂ] ℂ) (c : ℂ) {n : ℕ}
    (e : (Fin n → ℂ) ≃ₗ[ℂ] X) :
    Differentiable ℂ ((fun x => Complex.exp (L x + c)) ∘ e) := by
  have h : Differentiable ℂ fun s : Fin n → ℂ => (L.comp e.toLinearMap) s + c :=
    ((L.comp e.toLinearMap).toContinuousLinearMap.differentiable).add_const c
  exact h.cexp

/-- The product of a constant, the exponential of an affine function and a regularized orthant
integral with affine exponents is meromorphic in linear coordinates with domain of holomorphy
`affineNonvanishing L c`. -/
theorem isMeromorphicInCoordinatesOn_cexp_mul_negativeOrthantRegularizedIntegral
    [FiniteDimensional ℂ X] {ι : Type*} [Fintype ι] (L₀ : X →ₗ[ℂ] ℂ) (c₀ a : ℂ)
    (L : ι → X →ₗ[ℂ] ℂ) (c : ι → ℂ) (hL : ∀ i, L i ≠ 0) (R : MvPolynomial ι ℂ) :
    IsMeromorphicInCoordinatesOn
      (fun x => a * Complex.exp (L₀ x + c₀) *
        negativeOrthantRegularizedIntegral (fun i => L i x + c i) R)
      (affineNonvanishing L c) := by
  have h1 : IsMeromorphicInCoordinatesOn (fun x => a * Complex.exp (L₀ x + c₀)) Set.univ :=
    isMeromorphicInCoordinatesOn_univ fun n e =>
      (differentiable_cexp_affine_comp L₀ c₀ e).const_mul a
  have h2 := h1.mul (isMeromorphicInCoordinatesOn_negativeOrthantRegularizedIntegral L c hL R)
  rw [Set.univ_inter] at h2
  exact h2

end Coordinates

section RealDual

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Evaluation at a vector `v`, as a complex-linear form on `Hom_ℝ(E, ℂ)`. -/
def evalAt (v : E) : (E →ₗ[ℝ] ℂ) →ₗ[ℂ] ℂ where
  toFun ω := ω v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem evalAt_apply (v : E) (ω : E →ₗ[ℝ] ℂ) : evalAt v ω = ω v := rfl

/-- Evaluation at a nonzero vector is a nonzero linear form on `Hom_ℝ(E, ℂ)`. -/
theorem evalAt_ne_zero {v : E} (hv : v ≠ 0) : evalAt v ≠ 0 := by
  intro h
  apply hv
  refine (Module.forall_dual_apply_eq_zero_iff ℝ v).mp fun f => ?_
  have h1 := LinearMap.congr_fun h (Complex.ofRealCLM.toLinearMap.comp f)
  simpa using h1

end RealDual

end Langlands.Analysis.Meromorphic
