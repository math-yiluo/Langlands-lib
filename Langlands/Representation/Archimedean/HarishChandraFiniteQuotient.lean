import Langlands.Representation.Archimedean.ComplexSphericalLieGroup

/-! # Descent of one-parameter actions to finite-dimensional quotients -/

set_option autoImplicit false

noncomputable section

namespace Langlands.Archimedean

variable {K V E : Type*} [Monoid K]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]

/-- A surjective linear map whose kernel is preserved by a group action
transports the quotient representation to its codomain. -/
def representationOfSurjective (ρ : Representation ℂ K V) (q : V →ₗ[ℂ] E)
    (hq : Function.Surjective q)
    (hk : ∀ k v, q v = 0 → q (ρ k v) = 0) : Representation ℂ K E where
  toFun k := q.liftOfSurjective hq ⟨q.comp (ρ k),
    fun v hv => LinearMap.mem_ker.mpr (hk k v (LinearMap.mem_ker.mp hv))⟩
  map_one' := by
    ext e
    obtain ⟨v, rfl⟩ := hq e
    rw [LinearMap.equivOfSurjective_apply, LinearMap.comp_apply, map_one]
    rfl
  map_mul' k l := by
    ext e
    obtain ⟨v, rfl⟩ := hq e
    simp only [Module.End.mul_apply, LinearMap.equivOfSurjective_apply, LinearMap.comp_apply,
      map_mul]

@[simp] theorem representationOfSurjective_apply (ρ : Representation ℂ K V)
    (q : V →ₗ[ℂ] E) (hq : Function.Surjective q) (hk) (k : K) (v : V) :
    representationOfSurjective ρ q hq hk k (q v) = q (ρ k v) :=
  LinearMap.equivOfSurjective_apply hq _

variable [FiniteDimensional ℂ E]

/-- Uniqueness for a homogeneous linear differential equation expressed
through linear functionals on a finite-dimensional complex space. -/
theorem eq_zero_of_linear_coefficient_ode (A : Module.End ℂ E) (f : ℝ → E)
    (h : ∀ t (ℓ : E →ₗ[ℂ] ℂ), HasDerivAt (fun s => ℓ (f s)) (ℓ (A (f t))) t)
    (h₀ : f 0 = 0) (t : ℝ) : f t = 0 := by
  let b := Module.finBasis ℂ E
  let M : Matrix (Fin (Module.finrank ℂ E)) (Fin (Module.finrank ℂ E)) ℂ :=
    fun i j => b.coord j (A (b i))
  have hM (x : E) (j : Fin (Module.finrank ℂ E)) :
      b.coord j (A x) = ∑ i, b.coord i x * M i j := by
    conv_lhs => rw [← b.sum_repr x]
    simp only [M, map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply]
  have he := ComplexSphericalLieGroup.eq_zero_of_hasDerivAt_vecMul (A := M)
    (r := fun s i => b.coord i (f s)) (fun s => hasDerivAt_pi.mpr fun i => by
      simpa only [hM, Matrix.vecMul, dotProduct] using h s (b.coord i))
    (funext fun i => by simp [h₀])
  apply b.equivFun.injective
  ext i
  simpa only [Module.Basis.equivFun_apply, ← Module.Basis.coord_apply, map_zero, Pi.zero_apply]
    using congrFun (congrFun he t) i

/-- Differentiation along a one-parameter action can be shifted to any
parameter by acting on the vector before taking its derivative at zero. -/
theorem hasDerivAt_coefficient_of_additive_curve (ρ : Representation ℂ K V)
    (γ : ℝ → K) (hγ : ∀ s t, γ (s + t) = γ s * γ t)
    (B : Module.End ℂ V)
    (h₀ : ∀ (v : V) (ℓ : V →ₗ[ℂ] ℂ),
      HasDerivAt (fun s => ℓ (ρ (γ s) v)) (ℓ (B v)) 0)
    (v : V) (ℓ : V →ₗ[ℂ] ℂ) (t : ℝ) :
    HasDerivAt (fun s => ℓ (ρ (γ s) v)) (ℓ (B (ρ (γ t) v))) t := by
  have h := h₀ (ρ (γ t) v) ℓ
  rw [← sub_self t] at h
  refine (h.comp_sub_const t t).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  change ℓ (ρ (γ s) v) = ℓ (ρ (γ (s - t)) (ρ (γ t) v))
  rw [← Module.End.mul_apply, ← map_mul, ← hγ, sub_add_cancel]

/-- An infinitesimal intertwiner to a finite-dimensional space has kernel
preserved along a one-parameter action integrating the given operator. -/
theorem map_representation_curve_eq_zero (ρ : Representation ℂ K V)
    (γ : ℝ → K) (hγ₀ : γ 0 = 1) (hγ : ∀ s t, γ (s + t) = γ s * γ t)
    (B : Module.End ℂ V) (A : Module.End ℂ E) (q : V →ₗ[ℂ] E)
    (h₀ : ∀ (v : V) (ℓ : V →ₗ[ℂ] ℂ),
      HasDerivAt (fun s => ℓ (ρ (γ s) v)) (ℓ (B v)) 0)
    (hq : ∀ v, q (B v) = A (q v))
    (v : V) (hv : q v = 0) (t : ℝ) : q (ρ (γ t) v) = 0 := by
  apply eq_zero_of_linear_coefficient_ode A (fun s => q (ρ (γ s) v))
  · intro s ℓ
    simpa only [LinearMap.comp_apply, hq] using
      hasDerivAt_coefficient_of_additive_curve ρ γ hγ B h₀ v (ℓ.comp q) s
  · simpa only [hγ₀, map_one, Module.End.one_apply] using hv

end Langlands.Archimedean
