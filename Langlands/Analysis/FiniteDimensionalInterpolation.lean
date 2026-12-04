import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Interpolation in a finite-dimensional space of functions

Let `𝒫` be a finite-dimensional space of complex functions on a set `X`. There are finitely many
points `x_1, …, x_m` of `X` and functions `ℓ_1, …, ℓ_m ∈ 𝒫` such that
`p = ∑_j p(x_j) ℓ_j` for every `p ∈ 𝒫` (`Langlands.Analysis.exists_interpolation`): the
evaluations at the points of `X` span the dual of `𝒫`, finitely many of them separate `𝒫`, and
the map `p ↦ (p(x_j))_j` has a linear left inverse.

For the polynomial functions of bounded degree this is Lagrange interpolation at a unisolvent
set of points. -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Analysis

/-- **Interpolation in a finite-dimensional function space.** For a finite-dimensional space
`𝒫` of complex functions on `X` there are points `x_j ∈ X` and functions `ℓ_j ∈ 𝒫`,
`j = 1, …, m`, with `p(x) = ∑_j p(x_j) ℓ_j(x)` for all `p ∈ 𝒫` and `x ∈ X`. -/
theorem exists_interpolation {X : Type*} (Pol : Submodule ℂ (X → ℂ)) [FiniteDimensional ℂ Pol] :
    ∃ (m : ℕ) (pts : Fin m → X) (ℓ : Fin m → X → ℂ), (∀ j, ℓ j ∈ Pol) ∧
      ∀ p ∈ Pol, ∀ x, p x = ∑ j, p (pts j) * ℓ j x := by
  classical
  let ev : X → Module.Dual ℂ Pol := fun x => (LinearMap.proj x).comp Pol.subtype
  have hspan : Submodule.span ℂ (Set.range ev) = ⊤ := by
    rw [eq_top_iff]
    intro L _
    refine FiniteDimensional.mem_span_of_iInf_ker_le_ker ?_
    intro p hp
    have hp0 : p = 0 := Subtype.ext (funext fun x =>
      LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hp x))
    rw [hp0]
    exact Submodule.zero_mem _
  obtain ⟨f, hf, hfspan, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ (Set.range ev)
  choose pts hpts using hf
  let Ψ : Pol →ₗ[ℂ] (Fin (Module.finrank ℂ (Submodule.span ℂ (Set.range ev))) → ℂ) :=
    LinearMap.pi fun j => ev (pts j)
  have hΨ : LinearMap.ker Ψ = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro p hp
    apply (Module.forall_dual_apply_eq_zero_iff ℂ p).mp
    intro φ
    have hle : Submodule.span ℂ (Set.range f) ≤ LinearMap.ker (Module.Dual.eval ℂ Pol p) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, Module.Dual.eval_apply, ← hpts j]
      exact congrFun hp j
    have hφ : φ ∈ Submodule.span ℂ (Set.range f) := by
      rw [hfspan, hspan]
      trivial
    exact LinearMap.mem_ker.mp (hle hφ)
  obtain ⟨R, hR⟩ := Ψ.exists_leftInverse_of_injective hΨ
  refine ⟨_, pts, fun j => (R (Pi.single j 1) : X → ℂ), fun j => (R _).2, fun p hp x => ?_⟩
  have h1 : R (Ψ ⟨p, hp⟩) = (⟨p, hp⟩ : Pol) := LinearMap.congr_fun hR ⟨p, hp⟩
  have h2 : Ψ ⟨p, hp⟩ = ∑ j, p (pts j) • Pi.single j (1 : ℂ) := by
    funext j'
    simp [Ψ, ev, Finset.sum_apply, Pi.single_apply]
  rw [h2, map_sum] at h1
  simp only [map_smul] at h1
  have h3 := congrArg (fun q : Pol => (q : X → ℂ) x) h1
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] at h3
  exact h3.symm

end Langlands.Analysis
