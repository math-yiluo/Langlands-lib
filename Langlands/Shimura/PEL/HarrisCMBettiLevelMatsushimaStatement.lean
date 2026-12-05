import Langlands.Shimura.LevelRelativeCohomologyPresheaf
import Langlands.Shimura.PEL.HarrisCMBettiTowerMatsushimaStatement

/-! # Matsushima's formula at each small level of the Harris CM Shimura varieties

`cmHarrisAutomorphicLevelCohomology D C ρ i` is the presheaf on small levels
`U ↦ ⨁_χ H^i(𝔤_ℂ, K∞; 𝒜_χ^{K_U} ⊗ W_{χ⁻¹})`, where `K_U` is the ordinary level of `U`, `𝒜_χ` the
automorphic forms of central character `χ` on the positive real scalars, and `W_{χ⁻¹}` the
coefficient vectors of central character `χ⁻¹`; transporters act by right translation of forms.
`CMHarrisBettiLevelMatsushimaStatement` asserts that for a division algebra it is isomorphic,
as a presheaf, to the complexified Betti cohomology `U ↦ ℂ ⊗_K H^i(Sh_U(ℂ), W)`.
See `HarrisCMBettiLevelMatsushimaStatement.md`.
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

/-- The relative Lie algebra cohomology `H^i(𝔤_ℂ, K∞; 𝒜_χ^{K} ⊗ W_{χ⁻¹})` of the automorphic
forms of central character `χ` fixed by a compact open level `K` of `GG(𝔸_f)`, as a presheaf on
compact open levels: an arrow with element `g` acts by right translation by `g` on forms. -/
abbrev cmHarrisAutomorphicCharacterLevelCohomology [IsScalarTower E F A] [Algebra K ℂ]
    (χ : positiveRealScalars →* ℂˣ) (i : ℕ) :
    (CompactOpenLevel D.rationalInvolution.FiniteAdelicPoints)ᵒᵖ ⥤ ModuleCat.{0} ℂ :=
  levelTensorCohomologyPresheaf
    (W := D.automorphicCharacterForms C (D.positiveRealScalarStabilizer C) χ)
    (E := D.coefficientCharacterVectors C (D.positiveRealScalarStabilizer C) χ⁻¹ ρ)
    (L := D.complexLieAlgebra)
    (σG := D.automorphicCharacterFiniteAction C (D.positiveRealScalarStabilizer C) χ)
    (D.automorphicCharacterKAction C (D.positiveRealScalarStabilizer C) χ
      (D.positiveRealScalarStabilizer_commute C))
    (D.automorphicCharacterLieAction C (D.positiveRealScalarStabilizer C) χ
      (D.positiveRealScalarStabilizer_ad C))
    (D.automorphicCharacterFiniteAction_commute_k C (D.positiveRealScalarStabilizer C) χ
      (D.positiveRealScalarStabilizer_commute C))
    (D.automorphicCharacterFiniteAction_commute_lie C (D.positiveRealScalarStabilizer C) χ
      (D.positiveRealScalarStabilizer_ad C))
    (D.archimedeanPair C)
    (D.coefficientCharacterKAction C (D.positiveRealScalarStabilizer C) χ⁻¹
      (D.positiveRealScalarStabilizer_commute C) ρ)
    (D.coefficientCharacterLieAction C (D.positiveRealScalarStabilizer C) χ⁻¹
      (D.positiveRealScalarStabilizer_ad C) ρ) i

/-- The automorphic side of Matsushima's formula at each small level: the presheaf
`U ↦ ⨁_χ H^i(𝔤_ℂ, K∞; 𝒜_χ^{K_U} ⊗ W_{χ⁻¹})` on the small CM levels, where `K_U` is the ordinary
level of `U` (`cmHarrisInverseOppositeLevel`) and a transporter acts by right translation by its
ordinary element. -/
def cmHarrisAutomorphicLevelCohomology [IsCMField F] [IsScalarTower E F A]
    [IsScalarTower ℚ F A] [Algebra K ℂ] (i : ℕ) : (SmallCMLevel D)ᵒᵖ ⥤ ModuleCat.{0} ℂ :=
  directSumPresheaf fun χ : positiveRealScalars →* ℂˣ =>
    (cmHarrisInverseOppositeLevel D).op ⋙ cmHarrisAutomorphicCharacterLevelCohomology D C ρ χ i

/-- **Matsushima's formula at each small level** (Borel–Wallach, Corollary VII.2.7 and
Theorem VII.5.2; Harris–Taylor 2001, §III.2, printed p. 103): if `A` is a division algebra, then
for every embedding `K → ℂ` and every degree `i`, the complexified Betti cohomology
`U ↦ ℂ ⊗_K H^i(Sh_U(ℂ), W)` is isomorphic, as a presheaf on the small CM levels, to
`U ↦ ⨁_χ H^i(𝔤_ℂ, K∞; 𝒜_χ^{K_U} ⊗ W_{χ⁻¹})`, the sum over the characters `χ` of the positive
real scalars, with Betti pullbacks corresponding to right translation of forms. -/
def CMHarrisBettiLevelMatsushimaStatement
    [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] [Module.Finite K W] : Prop :=
  D.IsDivision → ∀ [Algebra K ℂ] (i : ℕ),
    Nonempty (cmHarrisBettiLevelCohomology D C ρ i ⋙
        extensionUsingAlgebra (inferInstance : Algebra K ℂ) ≅
      cmHarrisAutomorphicLevelCohomology D C ρ i)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
