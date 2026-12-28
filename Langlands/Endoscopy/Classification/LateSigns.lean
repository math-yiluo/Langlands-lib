import Langlands.Endoscopy.Classification.LateQuadratic

/-! # Quadratic determinants with prescribed archimedean signs -/

noncomputable section
set_option autoImplicit false
open scoped Classical NumberField
namespace Langlands.Endoscopy.Classification
open Langlands.Global

universe i

/-- Arthur §7.2, p. 399. The archimedean choices are local data on the
whole infinite factor. The finite set `S` takes precedence over `R`. -/
def LateSignsStatement : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    {I : Type i} [Finite I] (S R : Finset (FinitePlace K))
    (σ : I → (InfiniteAdeles K)ˣ →ₜ* ℂˣ)
    (η : I → ∀ v : S, (FiniteCompletion K v.val)ˣ →ₜ* ℂˣ),
    (∀ j, σ j ^ 2 = 1) → (∀ j v, η j v ^ 2 = 1) →
    ∃ χ : I → HeckeCharacter K,
      (∀ j, χ j ^ 2 = 1 ∧ (χ j).atInfinity = σ j ∧
        (χ j).HasPrescribedFiniteComponents S (η j) ∧
        (σ j = 1 → (∀ v, η j v = 1) → χ j = 1)) ∧
      ∀ v ∉ S,
        ((v ∈ R ∨ (2 : 𝓞 K) ∈ v.asIdeal) → ∀ j, (χ j).finiteComponent v = 1) ∧
        (∀ j, PacketTable.SimpleLifts.Tame ((χ j).finiteComponent v)) ∧
        ∀ i j, ¬ (χ i).IsUnramifiedAt v → ¬ (χ j).IsUnramifiedAt v → i = j

end Langlands.Endoscopy.Classification
