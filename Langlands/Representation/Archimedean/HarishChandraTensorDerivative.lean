import Langlands.Representation.Archimedean.HarishChandraPair
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Weak derivatives of tensor coefficient actions -/

open scoped BigOperators TensorProduct

set_option autoImplicit false

namespace Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K L V W : Type*} [Group K] [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

/-- Weak derivatives of the factor actions give the tensor Lie action on a tensor product
with a finite-dimensional second factor. -/
theorem hasDerivAt_tprod_of_hasDerivAt
    {ρ : Representation ℂ K V} {τ : Representation ℂ K W}
    {π : L →ₗ⁅ℂ⁆ Module.End ℂ V} {σ : L →ₗ⁅ℂ⁆ Module.End ℂ W}
    {γ : ℝ → K} {Y : L} (hγ : γ 0 = 1)
    (hρ : ∀ (v : V) (ℓ : Module.Dual ℂ V),
      HasDerivAt (fun t => ℓ (ρ (γ t) v)) (ℓ (π Y v)) 0)
    (hτ : ∀ (w : W) (ℓ : Module.Dual ℂ W),
      HasDerivAt (fun t => ℓ (τ (γ t) w)) (ℓ (σ Y w)) 0)
    (z : V ⊗[ℂ] W) (ℓ : Module.Dual ℂ (V ⊗[ℂ] W)) :
    HasDerivAt (fun t => ℓ ((ρ.tprod τ) (γ t) z)) (ℓ (lieTensorRepresentation π σ Y z)) 0 := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' =>
    simpa only [map_add] using hz.fun_add hz'
  | tmul v w =>
    let b := Module.finBasis ℂ W
    let ℓb (i : Fin (Module.finrank ℂ W)) : Module.Dual ℂ V :=
      ℓ.comp ((TensorProduct.mk ℂ V W).flip (b i))
    have expand (u : V) (x : W) : ℓ (u ⊗ₜ[ℂ] x) = ∑ i, b.coord i x * ℓb i u := by
      calc
        _ = ℓ (u ⊗ₜ[ℂ] (∑ i, b.coord i x • b i)) :=
          congrArg (fun y => ℓ (u ⊗ₜ[ℂ] y)) (b.sum_repr x).symm
        _ = _ := by
          simp only [TensorProduct.tmul_sum, TensorProduct.tmul_smul, map_sum, map_smul,
            smul_eq_mul, ℓb]
          rfl
    have h := HasDerivAt.fun_sum (u := Finset.univ)
      fun i _ => (hτ w (b.coord i)).mul (hρ v (ℓb i))
    have hstart : ∀ i, b.coord i (τ (γ 0) w) = b.coord i w := by simp [hγ]
    have hstart' : ∀ i, ℓb i (ρ (γ 0) v) = ℓb i v := by simp [hγ]
    simp only [hstart, hstart'] at h
    simp only [Representation.tprod_apply, TensorProduct.map_tmul, lieTensorRepresentation_tmul,
      map_add]
    convert h using 1
    · funext t
      exact expand _ _
    · rw [expand (π Y v) w, expand v (σ Y w), ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring

end Langlands.Archimedean
