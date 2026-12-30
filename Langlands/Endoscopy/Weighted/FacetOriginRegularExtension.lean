import Langlands.CommutativeAlgebra.SeparableSectionDivisibility
import Langlands.Endoscopy.Weighted.FacetOriginParameterCriterion
import Mathlib.RingTheory.Localization.BaseChange

/-! # Extending functions and their Galois translates from the generic fibre -/

noncomputable section

namespace Langlands.Endoscopy.Weighted.Facet.OriginFibre

open LocalGalois.Separable
open scoped TensorProduct nonZeroDivisors

universe r u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000
set_option maxRecDepth 8000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]

local notation "K" => SeparableClosure F
local notation "O" => sepClosureIntegers F
local notation "ι" => algebraMap O K

variable {D : Type u} [CommRing D] [Algebra (sepClosureIntegers F) D]
    [Algebra.Smooth (sepClosureIntegers F) D]

/-- Clear the denominator of a regular function, test divisibility on the
sections, then cancel the denominator back on the generic fibre. -/
theorem integral_representative
    (hdiv : CommutativeAlgebra.SeparableSectionDivisibilityStatement.{u})
    (z : K ⊗[O] D)
    (hz : ∀ y : D →ₐ[O] O,
      AlgHom.liftEquiv O K D K ((Algebra.ofId O K).comp y) z ∈ O) :
    ∃ a : D, (1 : K) ⊗ₜ[O] a = z := by
  let T := K ⊗[O] D
  obtain ⟨⟨b, d⟩, hd⟩ := IsLocalizedModule.surj
    ((O)⁰) (TensorProduct.mk O K D 1) z
  change (d : O) • z = 1 ⊗ₜ[O] b at hd
  have hd0 : (d : O) ≠ 0 := nonZeroDivisors.ne_zero d.property
  have hb : algebraMap O D (d : O) ∣ b := by
    refine hdiv F (d : O) hd0 b fun y => ?_
    let ev : T →ₐ[O] K :=
      (AlgHom.liftEquiv O K D K ((Algebra.ofId O K).comp y)).restrictScalars O
    let w : O := ⟨ev z, hz y⟩
    have hev : ev (1 ⊗ₜ[O] b) = ι (y b) := by
      change (1 : K) • ι (y b) = _
      exact one_smul K _
    have he := congrArg ev hd
    rw [map_smul, Algebra.smul_def, hev] at he
    refine ⟨w, (IsFractionRing.injective O K) ?_⟩
    rw [map_mul]
    exact he.symm
  obtain ⟨a, ha⟩ := hb
  have hu : IsUnit (algebraMap O T (d : O)) := by
    rw [IsScalarTower.algebraMap_apply O K T]
    exact (isUnit_iff_ne_zero.mpr (by
      simpa only [map_zero] using (IsFractionRing.injective O K).ne hd0)).map (algebraMap K T)
  refine ⟨a, hu.mul_left_cancel ?_⟩
  rw [← Algebra.smul_def, ← Algebra.smul_def, hd, ha, ← Algebra.smul_def,
    TensorProduct.tmul_smul]

variable {k : Type r} [Field k] [Finite k] {A : FieldFrame k F} (B : TameFrame A)
    {X : Type u} [MulAction Gal(SeparableClosure F/F) X]
    (q : (D →ₐ[sepClosureIntegers F] sepClosureIntegers F) → X)

/-- The representative of the identity translate agrees on the generic
fibre itself, hence also after evaluation with dual number coefficients. -/
theorem tame_realization_of_integral_translates
    (hdiv : CommutativeAlgebra.SeparableSectionDivisibilityStatement.{u})
    (g : X → K) (H : Subgroup Gal(K/F))
    (ho : IsOpen (H : Set Gal(K/F))) (ht : B.tameField.fixingSubgroup ≤ H)
    (hdef : ∀ σ ∈ H, ∀ p : X, g (σ • p) = σ (g p))
    (z : Gal(K/F) → K ⊗[O] D)
    (hz : ∀ (σ : Gal(K/F)) (y : D →ₐ[O] O), g (σ • q y) =
      σ (AlgHom.liftEquiv O K D K ((Algebra.ofId O K).comp y) (z σ)))
    (hint : ∀ (σ : Gal(K/F)) (y : D →ₐ[O] O), g (σ • q y) ∈ O) :
    ∃ a : D, HasTameRealization B q a ∧ (1 : K) ⊗ₜ[O] a = z 1 := by
  have hr (σ : Gal(K/F)) : ∃ a : D, (1 : K) ⊗ₜ[O] a = z σ := by
    refine integral_representative hdiv (z σ) fun y => ?_
    have h := hint σ y
    rw [hz, Valuation.mem_valuationSubring_iff, val_galois] at h
    exact h
  choose a ha using hr
  have he (σ : Gal(K/F)) (y : D →ₐ[O] O) : g (σ • q y) = σ (ι (y (a σ))) := by
    rw [hz, ← ha, AlgHom.liftEquiv_tmul, one_smul]
    rfl
  refine ⟨a 1, ⟨g, H, ho, ht, hdef, ?_, fun σ => ⟨a σ, he σ⟩⟩, ha 1⟩
  intro y
  simpa only [one_smul, AlgEquiv.one_apply] using he 1 y

end Langlands.Endoscopy.Weighted.Facet.OriginFibre
