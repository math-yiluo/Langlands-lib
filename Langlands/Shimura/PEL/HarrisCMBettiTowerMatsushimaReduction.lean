import Langlands.Shimura.PEL.HarrisCMBettiLevelMatsushimaStatement
import Langlands.Shimura.SmallLevelRelativeCohomologyTower

/-! # Matsushima's formula for the Betti tower from Matsushima's formula at each level

Matsushima's formula at each small level (`CMHarrisBettiLevelMatsushimaStatement`) implies
Matsushima's formula for the complexified Betti tower (`CMHarrisBettiTowerMatsushimaStatement`):
the automorphic forms of each central character form a smooth representation of `GG(𝔸_f)`, so
the general comparison `nonempty_levelCohomologyDirectSum_towerEquiv` for towers of relative
cohomology of fixed vectors applies. See `HarrisCMBettiTowerMatsushimaReduction.md`.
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

omit [Module.Finite ℚ A] in
/-- `GG(𝔸_f)` acts smoothly on the automorphic forms of central character `χ`: every form is
fixed by a compact open subgroup. -/
theorem isSmooth_cmHarrisAutomorphicCharacterFiniteAction [IsScalarTower E F A]
    [IsScalarTower ℚ F A] (χ : positiveRealScalars →* ℂˣ) :
    IsSmooth (V := D.automorphicCharacterForms C (D.positiveRealScalarStabilizer C) χ)
      (D.automorphicCharacterFiniteAction C (D.positiveRealScalarStabilizer C) χ) := by
  intro v
  obtain ⟨-, ⟨U, hU⟩, -, -⟩ :=
    (D.mem_smoothAutomorphicForms_iff C _).mp (D.automorphicToSmooth_mem C v.1)
  refine ⟨U.openSubgroup, (Representation.mem_invariants _ _).mpr fun u => ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  funext p
  exact (D.finiteTranslation_apply_coe u.1 (D.automorphicToSmooth C v.1) p).trans (hU u.1 u.2 p)

/-- **Matsushima's formula for the Betti tower from the level-wise formula.** If the complexified
Betti cohomology of the small levels is isomorphic, as a presheaf on the small CM levels, to
`U ↦ ⨁_χ H^i(𝔤_ℂ, K∞; 𝒜_χ^{K_U} ⊗ W_{χ⁻¹})`, then the complexified Betti tower
`colim_U ℂ ⊗_K (I → H^i(Sh_U(ℂ), W))` is isomorphic, as a representation of `GG(𝔸_f)`, to
`⨁_{(j, χ) ∈ I × X} H^i(𝔤_ℂ, K∞; 𝒜_χ ⊗ W_{χ⁻¹})`. -/
theorem cmHarrisBettiTowerMatsushimaStatement_of_level [IsCMField F] [IsScalarTower E F A]
    [IsScalarTower ℚ F A] [Module.Finite K W]
    (h : CMHarrisBettiLevelMatsushimaStatement D C ρ) :
    CMHarrisBettiTowerMatsushimaStatement D C ρ := by
  intro hdiv _ I _ i
  obtain ⟨Θ⟩ := h hdiv i
  have := D.finite_complexLieAlgebra
  exact nonempty_levelCohomologyDirectSum_towerEquiv (cmHarrisInverseOppositeLevel D)
    (W := fun χ => D.automorphicCharacterForms C (D.positiveRealScalarStabilizer C) χ)
    (E := fun χ => D.coefficientCharacterVectors C (D.positiveRealScalarStabilizer C) χ⁻¹ ρ)
    (L := D.complexLieAlgebra)
    (fun χ => D.automorphicCharacterFiniteAction C (D.positiveRealScalarStabilizer C) χ)
    (fun χ => D.automorphicCharacterKAction C (D.positiveRealScalarStabilizer C) χ
      (D.positiveRealScalarStabilizer_commute C))
    (fun χ => D.automorphicCharacterLieAction C (D.positiveRealScalarStabilizer C) χ
      (D.positiveRealScalarStabilizer_ad C))
    (fun χ => D.automorphicCharacterFiniteAction_commute_k C (D.positiveRealScalarStabilizer C) χ
      (D.positiveRealScalarStabilizer_commute C))
    (fun χ => D.automorphicCharacterFiniteAction_commute_lie C (D.positiveRealScalarStabilizer C)
      χ (D.positiveRealScalarStabilizer_ad C))
    (D.archimedeanPair C)
    (fun χ => D.coefficientCharacterKAction C (D.positiveRealScalarStabilizer C) χ⁻¹
      (D.positiveRealScalarStabilizer_commute C) ρ)
    (fun χ => D.coefficientCharacterLieAction C (D.positiveRealScalarStabilizer C) χ⁻¹
      (D.positiveRealScalarStabilizer_ad C) ρ) i
    (cmHarrisBettiLevelCohomology D C ρ i) Θ (fun _ => rfl)
    (fun O => exists_inverseOpposite_le O.toSubgroup O.isOpen)
    (isSmooth_cmHarrisAutomorphicCharacterFiniteAction D C) I
    (isLevelTrivial_cmHarrisComplexBettiLevelCohomology D C ρ I i)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
