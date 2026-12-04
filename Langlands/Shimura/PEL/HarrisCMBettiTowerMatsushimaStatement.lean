import Langlands.Shimura.PEL.HarrisCMMatsushimaBettiReduction
import Langlands.Shimura.Unitary.SimilitudeAutomorphicNormOneRestriction
import Langlands.Shimura.Unitary.SimilitudeAutomorphicCharacterCohomology

/-! # Matsushima's formula for the complexified Betti tower of the Harris CM Shimura varieties -/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

set_option autoImplicit false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules Langlands.AlgebraicGeometry
open Langlands.Shimura.Coefficients Langlands.Geometry Langlands.Global AdelicFunctoriality
open Langlands.Shimura.CompactOpenLevel Langlands.Shimura.RestrictedLevelColimit
open Langlands.Shimura.SmallLevelGaloisTower KottwitzReal

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 1))
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1)
    (harrisCMSection E (algebraMap L F) τ₀))
  [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)

/-- **Matsushima's formula for the Harris CM tower** (Borel–Wallach, Theorem VII.5.2;
Harris–Taylor 2001, §III.2, printed p. 103): if `A` is a division algebra, then for every
embedding `K → ℂ`, every finite type `I` and every degree `i`, the complexified Betti tower
`colim_U ℂ ⊗_K (I → H^i(Sh_U(ℂ), W))` is isomorphic, as a representation of `GG(𝔸_f)`, to the
direct sum over `I` and over the characters `χ` of the positive real scalars of the relative Lie
algebra cohomology `H^i(𝔤_ℂ, K∞; 𝒜_χ ⊗ W_{χ⁻¹})`, where `𝒜_χ` is the space of automorphic forms
of central character `χ` and `W_{χ⁻¹}` the coefficient vectors of central character `χ⁻¹`. -/
def CMHarrisBettiTowerMatsushimaStatement
    [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] [Module.Finite K W] : Prop :=
  D.IsDivision → ∀ [Algebra K ℂ] (I : Type) [Finite I] (i : ℕ),
    Nonempty ((towerAction (cmHarrisComplexBettiLevelCohomology D C ρ I i)
        (isLevelTrivial_cmHarrisComplexBettiLevelCohomology D C ρ I i)).V.representation.Equiv
      (Representation.directSum fun p : I × (positiveRealScalars →* ℂˣ) =>
        D.automorphicCharacterCohomologyAction C (D.positiveRealScalarStabilizer C) p.2
          (D.positiveRealScalarStabilizer_commute C) (D.positiveRealScalarStabilizer_ad C) ρ i))

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
