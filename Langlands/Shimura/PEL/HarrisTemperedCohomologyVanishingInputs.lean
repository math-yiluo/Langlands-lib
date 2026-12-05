import Langlands.Shimura.PEL.HarrisEulerPoincareTraceInputs
import Langlands.Representation.Archimedean.RealGenericLargeReduction

/-! # Inputs of the tempered cohomology vanishing for the Harris similitude group

Three propositions about the real points of the Harris similitude group from which
`HarrisTemperedCohomologyVanishingStatement` follows (the module
`Langlands.Shimura.PEL.HarrisTemperedCohomologyVanishingReduction` proves the
implication):

* `HarrisFinitePartInfinitesimalCharacterStatement`: the centre of `U(𝔤)` acts by
  scalars on the `K_∞`-finite vectors of an irreducible admissible Hilbert
  representation with a central character (Borel–Wallach 0.2.5, extended across the
  components of the real group that `K_∞` does not meet).
* `HarrisCohomologyInfinitesimalCharacterStatement`: a representation with an
  infinitesimal character and nonzero relative Lie algebra cohomology with coefficients
  in `ξ` has the infinitesimal character of the contragredient of `ξ` (Wigner's lemma,
  Borel–Wallach I.5.3(ii)).
* `HarrisTemperedCohomologicalDiscreteSeriesStatement`: a tempered representation with
  central character `χ⁻¹`, the infinitesimal character of the contragredient of `ξ`
  and nonzero cohomology with coefficients in `ξ` is essentially discrete series
  (Borel–Wallach III.5.1 and III.5.2(iii)).

The file states them and does not prove them. -/

noncomputable section

open Algebra NumberField MeasureTheory MeasureTheory.Measure Langlands.Archimedean

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

universe u v w a h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)

/-- The centre of `U(𝔤)` acts by scalars on the `K_∞`-finite vectors of an irreducible
admissible Hilbert representation of the real points with a central character: the
differentiated action has an infinitesimal character. -/
def HarrisFinitePartInfinitesimalCharacterStatement : Prop :=
  ∀ (χ : Subgroup.center G →* ℂˣ) (P : RealRepresentation.{u,v,w,h} D C),
    HasCentralCharacter σ P.linearAction χ → HasInfinitesimalCharacter P.lie

/-- Wigner's lemma for the whole centre of `U(𝔤)` (Borel–Wallach I.5.3(ii)): if the
irreducible `ξ` has central character `χ`, `π` has central character `χ⁻¹`, the
differentiated action of `π` has an infinitesimal character, and the relative Lie algebra
cohomology of `π` with coefficients in `ξ` is nonzero in some degree, then the centre of
`U(𝔤)` acts on `π` by the same scalars as on the contragredient of `ξ`. -/
def HarrisCohomologyInfinitesimalCharacterStatement [FiniteDimensional L W] : Prop :=
  IsIrreducibleCoefficient D ρ →
  ∀ χ : Subgroup.center G →* ℂˣ, HasCentralCharacter σ (D.coefficientRepresentation ρ) χ →
  ∀ P : RealRepresentation.{u,v,w,h} D C, HasCentralCharacter σ P.linearAction χ⁻¹ →
    HasInfinitesimalCharacter P.lie →
    ∀ i : ℕ, Nontrivial (relativeCohomology D C ρ P i) →
      HasDualInfinitesimalCharacter D C ρ P

/-- Tempered representations with cohomology are discrete series (Borel–Wallach III.5.1
and III.5.2(iii)): a tempered representation with central character `χ⁻¹` and the
infinitesimal character of the contragredient of `ξ`, whose relative Lie algebra
cohomology with coefficients in `ξ` is nonzero in some degree, is essentially discrete
series. -/
def HarrisTemperedCohomologicalDiscreteSeriesStatement [FiniteDimensional L W] : Prop :=
  IsIrreducibleCoefficient D ρ →
  ∀ χ : Subgroup.center G →* ℂˣ, HasCentralCharacter σ (D.coefficientRepresentation ρ) χ →
  ∀ μ : Measure G₁, IsHaarMeasure μ →
  ∀ P : RealRepresentation.{u,v,w,h} D C, HasCentralCharacter σ P.linearAction χ⁻¹ →
    P.IsTempered μ → HasDualInfinitesimalCharacter D C ρ P →
    ∀ i : ℕ, Nontrivial (relativeCohomology D C ρ P i) → P.IsDiscreteSeries μ

end Langlands.Shimura.KottwitzReal
