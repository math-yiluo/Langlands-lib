import Langlands.Endoscopy.Classification.LateFinite

/-! # Simultaneous choices of ordinary primary determinant characters -/

noncomputable section
set_option autoImplicit false
open scoped Classical NumberField
namespace Langlands.Endoscopy.Classification
open Langlands.Global

universe i

/-- The ordinary determinant prescription of Arthur §7.2, allowing an
arbitrary finite avoidance set outside the prescribed places. -/
def LateQuadraticStatement : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    {I : Type i} [Finite I] (S R : Finset (FinitePlace K))
    (ω : I → HeckeCharacter K) (η : I → ∀ v : S, (FiniteCompletion K v.val)ˣ →ₜ* ℂˣ),
    (∀ j, ω j ^ 2 = 1) → (∀ j v, η j v ^ 2 = 1) →
    ∃ χ : I → HeckeCharacter K,
      (∀ j, χ j ^ 2 = 1 ∧ (χ j).atInfinity = (ω j).atInfinity ∧
        (χ j).HasPrescribedFiniteComponents S (η j) ∧
        (ω j = 1 → (∀ v, η j v = 1) → χ j = 1)) ∧
      ∀ v ∉ S,
        ((v ∈ R ∨ (2 : 𝓞 K) ∈ v.asIdeal) → ∀ j, (χ j).finiteComponent v = 1) ∧
        (∀ j, PacketTable.SimpleLifts.Tame ((χ j).finiteComponent v)) ∧
        ∀ i j, ¬ (χ i).IsUnramifiedAt v → ¬ (χ j).IsUnramifiedAt v → i = j

end Langlands.Endoscopy.Classification
