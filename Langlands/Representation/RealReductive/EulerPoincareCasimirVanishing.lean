import Langlands.Representation.Archimedean.EquivariantWignerProof
import Langlands.Representation.RealReductive.Cohomology
import Langlands.Representation.RealReductive.HarishChandraModule
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-!
# Vanishing of Euler–Poincaré numbers from a Casimir element (Wigner's lemma)

Let `∑ⱼ aⱼ ⊗ bⱼ` be a symmetric tensor in `𝔤_ℂ ⊗ 𝔤_ℂ`, invariant under `𝔤_ℂ` and under `Ad(K)`
(the tensor of a Casimir element), with operators `Ω_V = ∑ⱼ π(aⱼ) π(bⱼ)` on a
`(𝔤_ℂ, K)`-module `V` and `Ω_W` on a finite-dimensional `(𝔤_ℂ, K)`-module `W`. If `Ω_V` is
the scalar `c` and `c` is not an eigenvalue of `Ω_W`, then `Ω_V ⊗ 1 - 1 ⊗ Ω_W` is bijective
on `V ⊗ W`, so all the cohomology `H^q(𝔤, K; V ⊗ W)` vanishes (`equivariantWigner`) and the
Euler–Poincaré number `ep(𝔤, K; V ⊗ W)` is zero
(`RealReductiveGroup.eulerPoincare_eq_zero_of_casimirOperator`).
-/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive

open Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w₁ w₂

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

namespace RealReductiveGroup

variable (R : RealReductiveGroup 𝔸 G) {V : Type w₁} [AddCommGroup V] [Module ℂ V]
  {W : Type w₂} [AddCommGroup W] [Module ℂ W]

/-- If the cohomology `H^q(𝔤, K; V ⊗ W)` vanishes in every degree, the Euler–Poincaré number
is zero. -/
theorem eulerPoincare_eq_zero_of_subsingleton (ρ : Representation ℂ R.maximalCompact V)
    (π : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V)
    (σK : Representation ℂ R.maximalCompact W)
    (σ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ W)
    (h : ∀ q, Subsingleton (R.cohomologyWithCoefficients ρ π σK σ q)) :
    R.eulerPoincare ρ π σK σ = 0 := by
  refine Finset.sum_eq_zero fun q _ => ?_
  have := h q
  rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero]

/-- `Ω_V ⊗ 1 - 1 ⊗ Ω_W` for `Ω_V = c` is `1 ⊗ (c - Ω_W)`. -/
theorem casimirDifference_eq_lTensor {ι : Type*} [Fintype ι] (a b : ι → R.complexLieAlgebra)
    (π : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V)
    (σ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ W) (c : ℂ)
    (hc : casimirOperator a b π = algebraMap ℂ (Module.End ℂ V) c) :
    casimirDifference a b π σ =
      (algebraMap ℂ (Module.End ℂ W) c - casimirOperator a b σ).lTensor V := by
  refine TensorProduct.ext' fun x y => ?_
  simp only [casimirDifference, hc, LinearMap.sub_apply, LinearMap.rTensor_tmul,
    LinearMap.lTensor_tmul, Module.algebraMap_end_apply, TensorProduct.tmul_sub,
    TensorProduct.smul_tmul]

/-- **Wigner's lemma for Euler–Poincaré numbers.** Let `(ρ, π)` and `(σK, σ)` be compatible
with the adjoint action of `K`, `W` finite-dimensional, and `∑ⱼ aⱼ ⊗ bⱼ` a symmetric tensor
invariant under `𝔤_ℂ` and `Ad(K)`. If `∑ⱼ π(aⱼ) π(bⱼ)` is the scalar `c` and `c` is not an
eigenvalue of `∑ⱼ σ(aⱼ) σ(bⱼ)`, then `ep(𝔤, K; V ⊗ W) = 0`. -/
theorem eulerPoincare_eq_zero_of_casimirOperator [FiniteDimensional ℂ W]
    (ρ : Representation ℂ R.maximalCompact V)
    (π : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V)
    (σK : Representation ℂ R.maximalCompact W)
    (σ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ W)
    (hρ : ∀ k X v, ρ k (π X v) = π (R.harishChandraPair.ad k X) (ρ k v))
    (hσ : ∀ k X w, σK k (σ X w) = σ (R.harishChandraPair.ad k X) (σK k w))
    {ι : Type*} [Fintype ι] (a b : ι → R.complexLieAlgebra)
    (hsym : ∑ j, a j ⊗ₜ[ℂ] b j = ∑ j, b j ⊗ₜ[ℂ] a j)
    (hinv : ∀ X : R.complexLieAlgebra, ∑ j, (⁅X, a j⁆ ⊗ₜ[ℂ] b j + a j ⊗ₜ[ℂ] ⁅X, b j⁆) = 0)
    (hgroup : ∀ k : R.maximalCompact,
      ∑ j, R.harishChandraPair.ad k (a j) ⊗ₜ[ℂ] R.harishChandraPair.ad k (b j) =
        ∑ j, a j ⊗ₜ[ℂ] b j)
    (c : ℂ) (hc : casimirOperator a b π = algebraMap ℂ (Module.End ℂ V) c)
    (hW : ∀ w : W, casimirOperator a b σ w = c • w → w = 0) :
    R.eulerPoincare ρ π σK σ = 0 := by
  refine R.eulerPoincare_eq_zero_of_subsingleton ρ π σK σ
    (equivariantWigner R.harishChandraPair ρ σK π σ hρ hσ a b hsym hinv hgroup ?_)
  set A : Module.End ℂ W := algebraMap ℂ (Module.End ℂ W) c - casimirOperator a b σ with hAdef
  have hA : Function.Injective A := by
    refine (injective_iff_map_eq_zero A).mpr fun w hw => hW w ?_
    have hw' : c • w - casimirOperator a b σ w = 0 := by
      simpa only [hAdef, LinearMap.sub_apply, Module.algebraMap_end_apply] using hw
    exact (sub_eq_zero.mp hw').symm
  have hAb : Function.Bijective A := ⟨hA, LinearMap.injective_iff_surjective.mp hA⟩
  let e : W ≃ₗ[ℂ] W := LinearEquiv.ofBijective A hAb
  have h1 : (e : W →ₗ[ℂ] W) = A := LinearMap.ext fun _ => rfl
  have h2 : ((e.lTensor V : V ⊗[ℂ] W ≃ₗ[ℂ] V ⊗[ℂ] W) : V ⊗[ℂ] W →ₗ[ℂ] V ⊗[ℂ] W) =
      A.lTensor V := by
    rw [LinearEquiv.coe_lTensor, h1]
  rw [R.casimirDifference_eq_lTensor a b π σ c hc, ← hAdef, ← h2]
  exact (e.lTensor V).bijective

/-- The eigenvalues of an endomorphism of a finite-dimensional space, as a finite set. -/
def eigenvalueFinset [FiniteDimensional ℂ W] (T : Module.End ℂ W) : Finset ℂ :=
  (Module.End.finite_hasEigenvalue T).toFinset

/-- A vector `w` with `T w = c • w` for `c` outside the eigenvalues of `T` is zero. -/
theorem eq_zero_of_not_mem_eigenvalueFinset [FiniteDimensional ℂ W] {T : Module.End ℂ W}
    {c : ℂ} (hc : c ∉ eigenvalueFinset T) (w : W) (hw : T w = c • w) : w = 0 := by
  by_contra hne
  apply hc
  rw [eigenvalueFinset, Set.Finite.mem_toFinset]
  exact Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hw, hne⟩

end RealReductiveGroup

end Langlands.RealReductive
