import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateCentralizer

/-! # Transporting the centralizer of the field action -/

noncomputable section

set_option autoImplicit false

open scoped TensorProduct

namespace Langlands.Shimura.PEL.KottwitzPointCount

theorem virtualFieldCentralizer {L M R S : Type} [Field L] [Algebra ℚ L]
    [Field M] [Algebra ℚ M] [Ring R] [Algebra ℚ R] [Ring S] [Algebra L S]
    (ρ : M →ₐ[ℚ] R) (g : M) (ψ : L ⊗[ℚ] R →ₐ[L] S) :
    VirtualFieldCentralizerStatement ρ g ψ := by
  unfold VirtualFieldCentralizerStatement
  intro C f hψ hr
  let D := Subalgebra.centralizer L (Set.range f)
  let j := Algebra.TensorProduct.map (AlgHom.id L L) C.val
  have hj : Function.Injective j := Module.Flat.lTensor_preserves_injective_linearMap
    (M := L) C.val.toLinearMap Subtype.val_injective
  have hj' (x : L ⊗[ℚ] R) : (∃ z, j z = x) ↔ ∀ a, (1 : L) ⊗ₜ[ℚ] ρ a * x = x * (1 ⊗ₜ[ℚ] ρ a) := by
    change x ∈ (Algebra.TensorProduct.map (AlgHom.id ℚ L) C.val).range ↔ _
    unfold C
    rw [← Subalgebra.centralizer_coe_image_includeRight_eq_center_tensorProduct,
      Subalgebra.mem_centralizer_iff]
    constructor
    · intro h a
      exact h _ ⟨ρ a, ⟨a, rfl⟩, rfl⟩
    · rintro h _ ⟨_, ⟨a, rfl⟩, rfl⟩
      exact h a
  have hm (x : L ⊗[ℚ] R) : ψ x ∈ D ↔ ∃ z, j z = x := by
    unfold D
    rw [Subalgebra.mem_centralizer_iff, hj']
    constructor
    · intro h a
      apply hψ
      rw [map_mul, map_mul]
      exact h _ ⟨a, rfl⟩
    · rintro h _ ⟨a, rfl⟩
      simpa only [map_mul] using congrArg ψ (h a)
  let F : L ⊗[ℚ] C →ₐ[L] D := (ψ.comp j).codRestrict D fun z => (hm _).mpr ⟨z, rfl⟩
  have hi : Function.Injective F := fun _ _ he => hj (hψ (congrArg Subtype.val he))
  have hs : Function.Surjective F := by
    intro y
    have hc := y.property
    unfold D at hc
    rw [Subalgebra.mem_centralizer_iff] at hc
    obtain ⟨x, hx⟩ := hr y.val (hc _ ⟨g, rfl⟩).symm
    obtain ⟨z, rfl⟩ := (hm x).mp (hx.symm ▸ y.property)
    exact ⟨z, Subtype.ext hx⟩
  exact ⟨AlgEquiv.ofBijective F ⟨hi, hs⟩, fun _ _ => rfl⟩

end Langlands.Shimura.PEL.KottwitzPointCount
