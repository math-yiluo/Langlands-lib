import Langlands.Algebra.PerfectTensorPairing
import Langlands.Representation.Archimedean.AdmissibleGKInflation

/-! # Tensor invariants as intertwining maps -/

open Function Langlands.Algebra
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Archimedean

variable {k G V W : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] [FiniteDimensional k V]

variable (ρ : Representation k G V) (σ : Representation k G W)

/-- Tensor contraction identifies the diagonal tensor action with the
action on linear maps out of the dual of the finite-dimensional factor. -/
noncomputable def tensorContractionRepEquiv :
    (ρ.tprod σ).Equiv (Representation.linHom ρ.dual σ) := by
  let e := ((Module.evalEquiv k V).rTensor W).trans
    (dualTensorHomEquiv k (Module.Dual k V) W)
  have he : e.toLinearMap = tensorContraction (R := k) (M := V) (N := W) := rfl
  refine Representation.Equiv.mk e fun g ↦ LinearMap.ext fun t ↦ LinearMap.ext fun l ↦ ?_
  simp only [LinearMap.comp_apply, he, Representation.tprod_apply, tensorContraction_map,
    Representation.linHom_apply, Representation.dual_apply, inv_inv]
  rfl

/-- Invariant tensors correspond exactly to intertwiners from the dual. -/
noncomputable def tensorInvariantsEquivIntertwiningMap :
    (ρ.tprod σ).invariants ≃ₗ[k] ρ.dual.IntertwiningMap σ := by
  let E := tensorContractionRepEquiv ρ σ
  let e := E.toLinearEquiv
  have h (g : G) (v : V ⊗[k] W) : e (ρ.tprod σ g v) =
      (Representation.linHom ρ.dual σ) g (e v) :=
    Representation.IntertwiningMap.isIntertwining _ _ E.toIntertwiningMap g v
  have hinv : (ρ.tprod σ).invariants.map e.toLinearMap = (Representation.linHom ρ.dual σ).invariants := by
    ext t
    constructor
    · rintro ⟨v, hv, rfl⟩
      refine (Representation.mem_invariants _ _).mpr fun g ↦ ?_
      change (Representation.linHom ρ.dual σ) g (e v) = e v
      rw [← h, (Representation.mem_invariants _ _).mp hv g]
    · intro ht
      refine ⟨e.symm t, (Representation.mem_invariants _ _).mpr fun g ↦ ?_, e.apply_symm_apply t⟩
      apply e.injective
      rw [h, e.apply_symm_apply, (Representation.mem_invariants _ _).mp ht g]
  exact (e.ofSubmodules _ _ hinv).trans (Representation.invariantsEquivIntertwiningMap ρ.dual σ)

section Complex

variable {U Z : Type*} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
  [AddCommGroup Z] [Module ℂ Z] [TopologicalSpace G] [ContinuousInv G]

variable (τ : Representation ℂ G U) (υ : Representation ℂ G Z)

theorem continuous_dual_coefficients
    (hτ : ∀ (v : U) (l : U →ₗ[ℂ] ℂ), Continuous fun g ↦ l (τ g v))
    (v : Module.Dual ℂ U) (l : Module.Dual ℂ (Module.Dual ℂ U)) :
    Continuous fun g ↦ l (τ.dual g v) := by
  obtain ⟨w, rfl⟩ := (Module.evalEquiv ℂ U).surjective l
  change Continuous fun g : G ↦ v (τ g⁻¹ w)
  exact (hτ w v).comp continuous_inv

/-- Admissibility makes the invariants finite-dimensional when tensoring
with a finite-dimensional representation with continuous coefficients. -/
theorem finiteDimensional_tensorInvariants_of_isAdmissibleGKModule
    (hτ : ∀ (v : U) (l : U →ₗ[ℂ] ℂ), Continuous fun g ↦ l (τ g v))
    (hυ : IsAdmissibleGKModule υ) : FiniteDimensional ℂ (τ.tprod υ).invariants := by
  let : FiniteDimensional ℂ (τ.dual.IntertwiningMap υ) :=
    finiteDimensional_intertwiningMap_of_isAdmissible τ.dual υ
      (continuous_dual_coefficients τ hτ) hυ
  exact Module.Finite.equiv (tensorInvariantsEquivIntertwiningMap τ υ).symm

end Complex

end Langlands.Archimedean
