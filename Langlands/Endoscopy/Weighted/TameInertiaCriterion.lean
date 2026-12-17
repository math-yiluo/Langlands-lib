import Langlands.Endoscopy.Weighted.TameOperator

/-! # Absolute inertia in tame coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open LocalGalois.Separable IsLocalRing

/-- Restrict an absolute automorphism to a realization of a tame operator.
Its action on unramified residues is the first coordinate. -/
def TameInertiaCriterionStatement {k : Type*} [Field k] [Finite k] {F : Type*} [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} (B : TameFrame A) (τ : TameOperator k)
    (g : Gal(SeparableClosure F/F)) (σ : Gal(B.tameField/F)) : Prop :=
  τ.Realizes B σ → (∀ x : B.tameField, g x.val = (σ x).val) →
    (∀ x : fixedFieldIntegers F, ∃ y : fixedFieldIntegers F,
      g (fixedFieldToSepClosure F x.val) = fixedFieldToSepClosure F y.val ∧
      B.residue (residue _ y) = τ.gamma (B.residue (residue _ x))) ∧
    (g ∈ separableInertia F ↔ τ.gamma = 1)

end Langlands.Endoscopy.Weighted
