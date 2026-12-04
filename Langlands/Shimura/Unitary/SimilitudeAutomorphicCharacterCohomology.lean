import Langlands.Shimura.Unitary.SimilitudeAutomorphicCharacter
import Langlands.Representation.Archimedean.RelativeCohomologyRepresentation

/-!
# The finite-adelic action on the relative cohomology of central character forms

For a central character `χ` of `Z` (acting through `z : Z →* K∞`), the finite-adelic group
`GG(𝔸_f)` acts on the automorphic forms `𝒜_χ` of central character `χ`, commuting with `K∞` and
with `𝔤_ℂ`, hence on `H^i(𝔤_ℂ, K∞; 𝒜_χ ⊗ W_{χ⁻¹})`, where `W_{χ⁻¹}` is the space of coefficient
vectors of central character `χ⁻¹`. This action is semisimple when the action on `𝒜_χ` is.
See `SimilitudeAutomorphicCharacterCohomology.md`.
-/

noncomputable section

open scoped TensorProduct
open NumberField Algebra

set_option autoImplicit false

namespace Langlands.Shimura.CentralSimpleUnitaryData

open Langlands.Archimedean
open HarishChandraPair

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E F A : Type*} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  {Z : Type*} [Group Z] (z : Z →* D.archimedeanCentralizer C) (χ : Z →* ℂˣ)
  (hz : ∀ a k, Commute (z a) k) (had : ∀ a x, (D.archimedeanPair C).ad (z a) x = x)
  {K : Type} [Field K] [Algebra ℚ K] [Algebra K ℂ]
  {W : Type*} [AddCommGroup W] [Module K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)

/-- The representation of `GG(𝔸_f)` on `H^i(𝔤_ℂ, K∞; 𝒜_χ ⊗ W_{χ⁻¹})` by right translation of
the forms: `h` acts through the coefficient map `φ ⊗ w ↦ (h · φ) ⊗ w`. -/
abbrev automorphicCharacterCohomologyAction (i : ℕ) :=
  (D.archimedeanPair C).tensorCohomologyRepresentation (V := D.automorphicCharacterForms C z χ)
    (E := D.coefficientCharacterVectors C z χ⁻¹ ρ) (D.automorphicCharacterKAction C z χ hz)
    (D.automorphicCharacterLieAction C z χ had) (D.automorphicCharacterFiniteAction C z χ)
    (D.automorphicCharacterFiniteAction_commute_k C z χ hz)
    (D.automorphicCharacterFiniteAction_commute_lie C z χ had)
    (D.coefficientCharacterKAction C z χ⁻¹ hz ρ) (D.coefficientCharacterLieAction C z χ⁻¹ had ρ) i

/-- If `GG(𝔸_f)` acts semisimply on the forms of central character `χ`, it acts semisimply on
`H^i(𝔤_ℂ, K∞; 𝒜_χ ⊗ W_{χ⁻¹})` for finite-dimensional `W`. -/
theorem isSemisimpleRepresentation_automorphicCharacterCohomologyAction [Module.Finite K W]
    (h : Representation.IsSemisimpleRepresentation (V := D.automorphicCharacterForms C z χ)
      (D.automorphicCharacterFiniteAction C z χ)) (i : ℕ) :
    (D.automorphicCharacterCohomologyAction C z χ hz had ρ i).IsSemisimpleRepresentation := by
  have := D.finite_complexLieAlgebra
  exact (D.archimedeanPair C).isSemisimpleRepresentation_tensorCohomologyRepresentation _ _ _ _ _
    _ _ h i

end Langlands.Shimura.CentralSimpleUnitaryData
