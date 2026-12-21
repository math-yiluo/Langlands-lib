import Langlands.Endoscopy.Classification.SignedTensor

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Classification
open scoped TensorProduct

universe i b v

/-- One-dimensional lines of functionals on the occurring labels suffice for
invariance of a dual whose slices belong to those lines. -/
def SignedWhittakerStatement : Prop :=
  ∀ {I : Type i} [Fintype I] [DecidableEq I] {B : Type b}
    {V : B → Type v} [∀ a, AddCommGroup (V a)] [∀ a, Module ℂ (V a)]
    (d : I → B) (T : ∀ a, V a ≃ₗ[ℂ] V a)
    (L : ∀ a, Submodule ℂ (Module.Dual ℂ (V a))),
    (∀ j, Module.finrank ℂ (L (d j)) = 1) →
    (∀ j (ℓ : L (d j)), ℓ.val.comp (T (d j)).toLinearMap = ℓ.val) →
    ∀ Ω : Module.Dual ℂ (⨂[ℂ] j, V (d j)),
    (∀ (x : ∀ j, V (d j)) (j : I),
      Ω.comp ((PiTensorProduct.tprod ℂ).toLinearMap x j) ∈ L (d j)) →
    ∀ (σ : Equiv.Perm I) (h : ∀ j, d (σ j) = d j) (ε : I → ZMod 2),
      Ω.comp (SignedTensor.action d T σ h ε).toLinearMap = Ω

end Langlands.Endoscopy.Tempered
