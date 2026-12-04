import Langlands.Shimura.PEL.HarrisCMBettiTowerSemisimpleStatement
import Langlands.Shimura.PEL.HarrisCMBettiTowerMatsushimaStatement
import Langlands.Shimura.PEL.HarrisCMAutomorphicCharacterSemisimpleStatement

/-! # Semisimplicity of the Harris CM Betti tower from Matsushima's formula -/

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

/-- Matsushima's formula for the tower and the semisimplicity of the automorphic forms of each
positive real central character give the semisimplicity of the complexified Betti tower. -/
theorem cmHarrisComplexBettiTowerSemisimple_of_matsushima
    [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] [Module.Finite K W]
    (hM : CMHarrisBettiTowerMatsushimaStatement D C ρ)
    (hA : CMHarrisAutomorphicCharacterSemisimpleStatement D C) :
    CMHarrisComplexBettiTowerSemisimpleStatement D C ρ := by
  intro hdiv _ I _ i
  obtain ⟨e⟩ := hM hdiv I i
  let τ := fun p : I × (positiveRealScalars →* ℂˣ) =>
    D.automorphicCharacterCohomologyAction C (D.positiveRealScalarStabilizer C) p.2
      (D.positiveRealScalarStabilizer_commute C) (D.positiveRealScalarStabilizer_ad C) ρ i
  have hτ : ∀ p, (τ p).IsSemisimpleRepresentation := fun p =>
    D.isSemisimpleRepresentation_automorphicCharacterCohomologyAction C _ p.2 _ _ ρ (hA hdiv p.2) i
  have hτ' : ∀ p, ComplementedLattice (Subrepresentation (τ p)) := hτ
  exact Langlands.Representation.complementedLattice_of_equiv_directSum hτ' e

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
