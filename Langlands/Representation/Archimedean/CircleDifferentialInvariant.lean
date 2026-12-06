import Langlands.Representation.Archimedean.CircleWeightDifferential
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-! # Invariant subspaces for differentiated circle actions -/

noncomputable section

open Module

set_option autoImplicit false

namespace Langlands.Archimedean

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
variable {ρ : Representation ℂ Circle V} {A : Module.End ℂ V}

/-- Every finite-dimensional subspace invariant under a circle differential
is invariant under the circle action. -/
theorem HasCircleDifferential.mapsTo (hρ : HasCircleDifferential ρ A)
    (S : Submodule ℂ V) [FiniteDimensional ℂ S] (hA : ∀ v ∈ S, A v ∈ S)
    (z : Circle) : Set.MapsTo (ρ z) S S := by
  let T : Module.End ℂ S := A.restrict hA
  let q := S.mkQ
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  intro v hv
  apply (Submodule.Quotient.mk_eq_zero S).mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro ℓ
  let f (x : S) (s : ℝ) := ℓ (q (ρ (Circle.exp s) x.val))
  have hderiv (x : S) (s : ℝ) :
      HasDerivAt (f x) (Complex.I * f (T x) s) s := by
    have h := hρ.hasDerivAt x.val (ℓ.comp q) s
    simpa only [f, T, LinearMap.restrict_apply, LinearMap.comp_apply, map_smul, smul_eq_mul] using h
  have hf0 (x : S) : f x 0 = 0 := by
    change ℓ (q (ρ (Circle.exp 0) x.val)) = 0
    rw [Circle.exp_zero, map_one, Module.End.one_apply, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero S).mpr x.prop, map_zero]
  have hgen (mu : ℂ) (k : ℕ) (x : S) (hx : ((T - mu • 1) ^ k) x = 0) :
      ∀ s, f x s = 0 := by
    induction k generalizing x with
    | zero =>
      have hx' : x = 0 := by simpa only [pow_zero, Module.End.one_apply] using hx
      subst x
      intro s
      simp [f]
    | succ k ih =>
      let y := (T - mu • 1) x
      have hy : ((T - mu • 1) ^ k) y = 0 := by
        simpa only [y, pow_succ, Module.End.mul_apply] using hx
      have hTy : T x = y + mu • x := by
        simp only [y, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_add_cancel]
      have hD (s : ℝ) : HasDerivAt (f x) ((Complex.I * mu) * f x s) s := by
        have h := hderiv x s
        have hs : f (T x) s = mu * f x s := by
          rw [hTy]
          simp only [f, Submodule.coe_add, Submodule.coe_smul, map_add, map_smul, smul_eq_mul]
          exact (congrArg (· + mu * f x s) (ih y hy s)).trans (zero_add _)
        rw [hs, ← mul_assoc] at h
        exact h
      intro s
      rw [Langlands.Automorphic.OperatorRealization.eq_exp_mul_of_hasDerivAt hD, hf0, mul_zero]
  have htop : (⟨v, hv⟩ : S) ∈ ⨆ mu : ℂ, T.maxGenEigenspace mu := by
    rw [Module.End.iSup_maxGenEigenspace_eq_top]
    exact Submodule.mem_top
  change f ⟨v, hv⟩ t = 0
  refine Submodule.iSup_induction _ (motive := fun x : S => f x t = 0) htop ?_ ?_ ?_
  · intro mu x hx
    obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace T mu x).mp hx
    exact hgen mu k x hk t
  · simp [f]
  · intro x y hx hy
    change f (x + y) t = 0
    have hadd : f (x + y) t = f x t + f y t := by simp only [f, Submodule.coe_add, map_add]
    rw [hadd, hx, hy, add_zero]

/-- The circle action on a finite-dimensional differential-invariant subspace. -/
def HasCircleDifferential.subrepresentation (hρ : HasCircleDifferential ρ A)
    (S : Submodule ℂ V) [FiniteDimensional ℂ S] (hA : ∀ v ∈ S, A v ∈ S) :
    Subrepresentation ρ where
  toSubmodule := S
  apply_mem_toSubmodule z _ hx := hρ.mapsTo S hA z hx

variable {G : Type*} [Group G]

/-- Conjugating a circle subgroup conjugates the normalized differential
by the operator of the conjugating group element. -/
theorem hasCircleDifferential_conj (π : Representation ℂ G V) (γ : Circle →* G)
    (hγ : HasCircleDifferential (π.comp γ) A) (g : G) :
    HasCircleDifferential (π.comp ((MulAut.conj g).toMonoidHom.comp γ)) (π g * A * π g⁻¹) := by
  intro v ℓ
  have h := hγ (π g⁻¹ v) (ℓ.comp (π g))
  change HasDerivAt (fun t => ℓ (π (g * γ (Circle.exp t) * g⁻¹) v))
    (ℓ (Complex.I • (π g * A * π g⁻¹) v)) 0
  simp only [map_mul, Module.End.mul_apply, LinearMap.comp_apply, map_smul] at h ⊢
  exact h

end Langlands.Archimedean
