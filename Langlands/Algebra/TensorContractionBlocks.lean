import Langlands.Algebra.PerfectTensorPairing

/-! # Perfect tensors from perfect off-diagonal blocks -/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Algebra

variable {R M N F G Q T : Type*} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup F] [Module R F] [AddCommGroup G] [Module R G]
  [AddCommGroup Q] [Module R Q] [AddCommGroup T] [Module R T]
  (ιF : F →ₗ[R] M) (πM : M →ₗ[R] Q) (ιG : G →ₗ[R] N) (πN : N →ₗ[R] T)
  (t : M ⊗[R] N) (β₁ : Q ⊗[R] G) (β₂ : F ⊗[R] T)

/-- Contracting after the second quotient map is contraction of the second block. -/
lemma quotient_tensorContraction
    (h₂ : TensorProduct.map LinearMap.id πN t = TensorProduct.map ιF LinearMap.id β₂)
    (φ : Module.Dual R M) :
    πN (tensorContraction t φ) = tensorContraction β₂ (φ ∘ₗ ιF) := by
  have h := congrArg (fun z => tensorContraction z φ) h₂
  simp only [tensorContraction_map, LinearMap.dualMap_id, LinearMap.id_apply] at h
  exact h.trans rfl

/-- Contracting with a functional through the first quotient map is the first
block followed by the inclusion. -/
lemma tensorContraction_comp_quotient
    (h₁ : TensorProduct.map πM LinearMap.id t = TensorProduct.map LinearMap.id ιG β₁)
    (ψ : Module.Dual R Q) :
    tensorContraction t (ψ ∘ₗ πM) = ιG (tensorContraction β₁ ψ) := by
  have h := congrArg (fun z => tensorContraction z ψ) h₁
  simp only [tensorContraction_map, LinearMap.dualMap_id, LinearMap.id_apply] at h
  exact h

variable {ιF πM ιG πN t β₁ β₂}

/-- If the second block is perfect, the contraction of a functional lies in the
kernel of the second quotient map exactly when the functional vanishes on the
first submodule. -/
theorem tensorContraction_mem_ker_iff
    (h₂ : TensorProduct.map LinearMap.id πN t = TensorProduct.map ιF LinearMap.id β₂)
    (hβ₂ : Function.Injective (tensorContraction β₂)) (φ : Module.Dual R M) :
    tensorContraction t φ ∈ LinearMap.ker πN ↔ φ ∘ₗ ιF = 0 := by
  rw [LinearMap.mem_ker, quotient_tensorContraction ιF πN t β₂ h₂]
  exact map_eq_zero_iff _ hβ₂

/-- Perfect off-diagonal blocks make the contraction bijective, when the first
sequence is exact with surjective quotient map and functionals on the first
submodule extend. -/
theorem tensorContraction_bijective_of_blocks
    (hπM : Function.Surjective πM) (hexM : LinearMap.ker πM ≤ LinearMap.range ιF)
    (hG : Function.Injective ιG) (hexN : LinearMap.ker πN ≤ LinearMap.range ιG)
    (hext : ∀ χ : Module.Dual R F, ∃ φ : Module.Dual R M, φ ∘ₗ ιF = χ)
    (h₁ : TensorProduct.map πM LinearMap.id t = TensorProduct.map LinearMap.id ιG β₁)
    (h₂ : TensorProduct.map LinearMap.id πN t = TensorProduct.map ιF LinearMap.id β₂)
    (hβ₁ : Function.Bijective (tensorContraction β₁))
    (hβ₂ : Function.Bijective (tensorContraction β₂)) :
    Function.Bijective (tensorContraction t) := by
  have factor : ∀ φ : Module.Dual R M, φ ∘ₗ ιF = 0 → ∃ ψ : Module.Dual R Q, ψ ∘ₗ πM = φ := by
    intro φ hφ
    have hk : LinearMap.ker πM ≤ LinearMap.ker φ := by
      intro x hx
      obtain ⟨y, rfl⟩ := hexM hx
      exact LinearMap.congr_fun hφ y
    refine ⟨((LinearMap.ker πM).liftQ φ hk).comp
      (πM.quotKerEquivOfSurjective hπM).symm.toLinearMap, ?_⟩
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    have : (πM.quotKerEquivOfSurjective hπM).symm (πM x) = (LinearMap.ker πM).mkQ x :=
      (LinearEquiv.symm_apply_eq _).mpr rfl
    rw [this]
    rfl
  refine ⟨?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro φ hφ
    have hF : φ ∘ₗ ιF = 0 := (tensorContraction_mem_ker_iff h₂ hβ₂.1 φ).mp (by
      rw [LinearMap.mem_ker, hφ, map_zero])
    obtain ⟨ψ, rfl⟩ := factor φ hF
    have h := tensorContraction_comp_quotient πM ιG t β₁ h₁ ψ
    rw [hφ] at h
    have hψ : tensorContraction β₁ ψ = 0 := hG (h.symm.trans (map_zero ιG).symm)
    have : ψ = 0 := hβ₁.1 (hψ.trans (map_zero _).symm)
    rw [this, LinearMap.zero_comp]
  · intro n
    obtain ⟨χ, hχ⟩ := hβ₂.2 (πN n)
    obtain ⟨φ₀, hφ₀⟩ := hext χ
    have hn : n - tensorContraction t φ₀ ∈ LinearMap.ker πN := by
      rw [LinearMap.mem_ker, map_sub, quotient_tensorContraction ιF πN t β₂ h₂, hφ₀, hχ, sub_self]
    obtain ⟨g, hg⟩ := hexN hn
    obtain ⟨ψ, hψ⟩ := hβ₁.2 g
    refine ⟨φ₀ + ψ ∘ₗ πM, ?_⟩
    rw [map_add, tensorContraction_comp_quotient πM ιG t β₁ h₁ ψ, hψ, hg]
    abel

/-- For finite free modules, a tensor is perfect when its interchange is perfect. -/
theorem tensorContraction_bijective_of_comm [Module.Free R M] [Module.Finite R M]
    [Module.Free R N] [Module.Finite R N] (t : M ⊗[R] N)
    (h : Function.Bijective (tensorContraction (TensorProduct.comm R M N t))) :
    Function.Bijective (tensorContraction t) := by
  let e := LinearEquiv.ofBijective _ h
  have hC : tensorContraction t =
      (Module.evalEquiv R N).symm.toLinearMap ∘ₗ e.dualMap.toLinearMap := by
    apply LinearMap.ext
    intro φ
    apply (Module.evalEquiv R N).injective
    apply LinearMap.ext
    intro ψ
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    change ψ (tensorContraction t φ) = (e.dualMap φ) ψ
    rw [LinearEquiv.dualMap_apply]
    exact (tensorContraction_flip t φ ψ).symm
  rw [hC]
  exact ((Module.evalEquiv R N).symm.bijective).comp e.dualMap.bijective

end Langlands.Algebra
