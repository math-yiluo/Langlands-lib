import Langlands.Shimura.PEL.HarrisCMBettiLevelMatsushimaStatement
import Langlands.Shimura.Unitary.SimilitudeRationalSmoothFunctions
import Langlands.Shimura.LevelRelativeCohomologyIntertwiner

/-! # Automorphic forms and smooth functions of a central character in relative cohomology

For a character `χ` of the positive real scalars `ℝ_{>0} ⊆ K∞`, a compact open level `K` of
`GG(𝔸_f)` and a degree `i`, `cmHarrisAutomorphicSmoothCharacterMap D C ρ χ i K` is the map
`H^i(𝔤_ℂ, K∞; 𝒜_χ^K ⊗ W_{χ⁻¹}) → H^i(𝔤_ℂ, K∞; C^∞_χ^K ⊗ W_{χ⁻¹})` induced by the inclusion of
the automorphic forms of central character `χ` into the smooth `GG(ℚ)`-invariant functions of
central character `χ`. `CMHarrisAutomorphicSmoothLevelStatement` asserts that for a division
algebra it is bijective. See `HarrisCMAutomorphicSmoothLevelStatement.md`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules Langlands.AlgebraicGeometry
open Langlands.Shimura.Coefficients Langlands.Geometry Langlands.Global AdelicFunctoriality
open Langlands.Shimura.CompactOpenLevel Langlands.Shimura.RestrictedLevelColimit
open Langlands.Shimura.SmallLevelGaloisTower Langlands.Shimura.LevelHecke KottwitzReal

attribute [local instance 100] LieRing.ofAssociativeRing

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

local notation "z∞" => D.positiveRealScalarStabilizer C
local notation "hz∞" => D.positiveRealScalarStabilizer_commute C
local notation "had∞" => D.positiveRealScalarStabilizer_ad C

/-- The map `H^i(𝔤_ℂ, K∞; 𝒜_χ^K ⊗ W_{χ⁻¹}) → H^i(𝔤_ℂ, K∞; C^∞_χ^K ⊗ W_{χ⁻¹})` induced by the
inclusion of the automorphic forms of central character `χ` on the positive real scalars into
the smooth `GG(ℚ)`-invariant functions of central character `χ`, on the vectors fixed by a
subgroup `K` of `GG(𝔸_f)`. -/
abbrev cmHarrisAutomorphicSmoothCharacterMap [IsScalarTower E F A] [Algebra K ℂ]
    (χ : positiveRealScalars →* ℂˣ) (i : ℕ)
    (U : Subgroup D.rationalInvolution.FiniteAdelicPoints) :=
  fixedLevelIntertwinerCohomology
    (W := D.automorphicCharacterForms C z∞ χ) (V := D.rationalCharacterFunctions C z∞ χ)
    (E := D.coefficientCharacterVectors C z∞ χ⁻¹ ρ) (L := D.complexLieAlgebra)
    (σG := D.automorphicCharacterFiniteAction C z∞ χ)
    (τG := D.rationalCharacterFiniteAction C z∞ χ)
    (D.automorphicCharacterKAction C z∞ χ hz∞) (D.automorphicCharacterLieAction C z∞ χ had∞)
    (D.automorphicCharacterFiniteAction_commute_k C z∞ χ hz∞)
    (D.automorphicCharacterFiniteAction_commute_lie C z∞ χ had∞)
    (D.rationalCharacterKAction C z∞ χ hz∞) (D.rationalCharacterLieAction C z∞ χ had∞)
    (D.rationalCharacterFiniteAction_commute_k C z∞ χ hz∞)
    (D.rationalCharacterFiniteAction_commute_lie C z∞ χ had∞)
    (D.automorphicToRationalCharacter C z∞ χ)
    (D.automorphicToRationalCharacter_finiteAction C z∞ χ)
    (D.automorphicToRationalCharacter_kAction C z∞ χ hz∞)
    (D.automorphicToRationalCharacter_lieAction C z∞ χ had∞)
    (D.archimedeanPair C)
    (D.coefficientCharacterKAction C z∞ χ⁻¹ hz∞ ρ)
    (D.coefficientCharacterLieAction C z∞ χ⁻¹ had∞ ρ) i U

/-- **Automorphic forms compute the relative cohomology of smooth functions of a central
character** (derived from Borel–Wallach, Theorem VII.5.2, on the compact quotients of the
norm-one group): if `A` is a division algebra, then for every embedding `K → ℂ`, every
character `χ` of the positive real scalars, every compact open level `K` of `GG(𝔸_f)` and every
degree `i`, the map
`H^i(𝔤_ℂ, K∞; 𝒜_χ^K ⊗ W_{χ⁻¹}) → H^i(𝔤_ℂ, K∞; C^∞_χ^K ⊗ W_{χ⁻¹})` induced by the inclusion of
automorphic forms into smooth `GG(ℚ)`-invariant functions is bijective. -/
def CMHarrisAutomorphicSmoothLevelStatement [IsScalarTower E F A] [Module.Finite K W] : Prop :=
  D.IsDivision → ∀ [Algebra K ℂ] (χ : positiveRealScalars →* ℂˣ)
    (U : CompactOpenLevel D.rationalInvolution.FiniteAdelicPoints) (i : ℕ),
    Function.Bijective (cmHarrisAutomorphicSmoothCharacterMap D C ρ χ i U.subgroup)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
