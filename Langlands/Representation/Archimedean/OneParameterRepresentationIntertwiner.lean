import Langlands.Representation.Archimedean.ComplexSphericalLieGroup

/-! # Integrating intertwiners along one-parameter subgroups -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Archimedean

variable {G V W : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
  [Module ℂ W]

private theorem hasDerivAt_representation_shift (ρ : Representation ℂ G V)
    (γ : ℝ → G) (hγ : ∀ s t, γ (s + t) = γ s * γ t) (A : Module.End ℂ V)
    (h₀ : ∀ (v : V) (ℓ : V →ₗ[ℂ] ℂ),
      HasDerivAt (fun t => ℓ (ρ (γ t) v)) (ℓ (A v)) 0)
    (ℓ : V →ₗ[ℂ] ℂ) (v : V) (s : ℝ) :
    HasDerivAt (fun t => ℓ (ρ (γ t) v)) (ℓ (ρ (γ s) (A v))) s := by
  have h : HasDerivAt (fun t => (ℓ ∘ₗ ρ (γ s)) (ρ (γ t) v))
      ((ℓ ∘ₗ ρ (γ s)) (A v)) (s - s) := by
    rw [sub_self]
    exact h₀ v (ℓ ∘ₗ ρ (γ s))
  refine (h.comp_sub_const s s).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t => ?_)
  change ℓ (ρ (γ t) v) = ℓ (ρ (γ s) (ρ (γ (t - s)) v))
  rw [← Module.End.mul_apply, ← map_mul, ← hγ, add_sub_cancel]

/-- A Lie intertwiner for the derivatives of a one-parameter subgroup intertwines its
group actions. The first coefficient carrier is finite-dimensional. -/
theorem intertwines_oneParameter_of_derivatives [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (σ : Representation ℂ G W) (γ : ℝ → G)
    (hγ₀ : γ 0 = 1) (hγ : ∀ s t, γ (s + t) = γ s * γ t)
    (A : Module.End ℂ V) (B : Module.End ℂ W)
    (hρ : ∀ (v : V) (ℓ : V →ₗ[ℂ] ℂ),
      HasDerivAt (fun t => ℓ (ρ (γ t) v)) (ℓ (A v)) 0)
    (hσ : ∀ (w : W) (ℓ : W →ₗ[ℂ] ℂ),
      HasDerivAt (fun t => ℓ (σ (γ t) w)) (ℓ (B w)) 0)
    (e : V →ₗ[ℂ] W) (he : ∀ v, e (A v) = B (e v)) :
    ∀ t v, e (ρ (γ t) v) = σ (γ t) (e v) := by
  let D (t : ℝ) (ℓ : W →ₗ[ℂ] ℂ) : V →ₗ[ℂ] ℂ :=
    ℓ ∘ₗ (e ∘ₗ ρ (γ t) - σ (γ t) ∘ₗ e)
  have hD (t : ℝ) (ℓ : W →ₗ[ℂ] ℂ) (v : V) :
      D t ℓ v = ℓ (e (ρ (γ t) v)) - ℓ (σ (γ t) (e v)) := by
    simp [D]
  have hderiv (ℓ : W →ₗ[ℂ] ℂ) (v : V) (t : ℝ) :
      HasDerivAt (fun s => D s ℓ v) (D t ℓ (A v)) t := by
    have h₁ := hasDerivAt_representation_shift ρ γ hγ A hρ (ℓ ∘ₗ e) v t
    have h₂ := hasDerivAt_representation_shift σ γ hγ B hσ ℓ (e v) t
    rw [← he v] at h₂
    convert h₁.sub h₂ using 1
    · funext s
      simp only [hD, Pi.sub_apply, LinearMap.comp_apply]
    · simp only [hD, LinearMap.comp_apply]
  have hDzero (ℓ : W →ₗ[ℂ] ℂ) (v : V) : D 0 ℓ v = 0 := by
    rw [hD, hγ₀, map_one, map_one, Module.End.one_apply, Module.End.one_apply, sub_self]
  let b := Module.finBasis ℂ V
  let A₀ : Matrix (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V)) ℂ :=
    fun i j => b.repr (A (b j)) i
  have hsum (t : ℝ) (ℓ : W →ₗ[ℂ] ℂ) (j : Fin (Module.finrank ℂ V)) :
      D t ℓ (A (b j)) = ∑ i, D t ℓ (b i) * A₀ i j := by
    conv_lhs => rw [← b.sum_repr (A (b j))]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  have hz (ℓ : W →ₗ[ℂ] ℂ) (t : ℝ) : D t ℓ = 0 := by
    have hr := ComplexSphericalLieGroup.eq_zero_of_hasDerivAt_vecMul (A := A₀)
      (r := fun s j => D s ℓ (b j))
      (fun s => hasDerivAt_pi.mpr fun j => by
        convert hderiv ℓ (b j) s using 1
        rw [hsum]
        simp only [Matrix.vecMul, dotProduct])
      (funext fun j => hDzero ℓ (b j))
    exact b.ext fun j => by simpa using congrFun (congrFun hr t) j
  intro t v
  apply sub_eq_zero.mp
  refine (Module.forall_dual_apply_eq_zero_iff ℂ _).mp fun ℓ => ?_
  simpa only [hD, LinearMap.zero_apply, map_sub] using
    congrArg (fun f : V →ₗ[ℂ] ℂ => f v) (hz ℓ t)

end Langlands.Archimedean
