import Langlands.Shimura.Unitary.SimilitudeAutomorphicNormOneRestriction
import Langlands.Shimura.Unitary.DivisionCondition
import Mathlib.RepresentationTheory.Semisimple

/-! # Semisimplicity of Harris automorphic forms with a positive real central character -/

noncomputable section

open NumberField Algebra

set_option autoImplicit false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open KottwitzReal

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))

/-- **Semisimplicity of automorphic forms with a positive real central character**: if `A` is a
division algebra, then for every character `χ` of the positive real scalars
`A_G(ℝ)⁰ = ℝ_{>0}`, the finite-adelic group `GG(𝔸_f)` acts semisimply, by right translation, on
the automorphic forms of the Harris similitude group on which `ℝ_{>0}` acts through `χ`. -/
def CMHarrisAutomorphicCharacterSemisimpleStatement : Prop :=
  D.IsDivision → ∀ χ : positiveRealScalars →* ℂˣ,
    Representation.IsSemisimpleRepresentation
      (V := D.automorphicCharacterForms C (D.positiveRealScalarStabilizer C) χ)
      (D.automorphicCharacterFiniteAction C (D.positiveRealScalarStabilizer C) χ)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
