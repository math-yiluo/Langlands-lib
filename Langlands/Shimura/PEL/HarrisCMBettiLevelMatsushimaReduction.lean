import Langlands.Shimura.PEL.HarrisCMBettiSmoothLevelStatement
import Langlands.Shimura.PEL.HarrisCMAutomorphicSmoothLevelStatement
import Langlands.Shimura.PEL.HarrisCMCoefficientCharacterSplitting
import Langlands.Shimura.LevelRelativeCohomologyCharacterInclusion
import Langlands.Shimura.DirectSumPresheafMaps

/-! # Reduction of fixed-level Matsushima to the two analytic comparisons

See `HarrisCMBettiLevelMatsushimaReduction.md`.
-/

noncomputable section

open CategoryTheory Opposite
open scoped Classical TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.Shimura.LevelHecke KottwitzReal

attribute [local instance 100] LieRing.ofAssociativeRing

section CentralCharacterComparison

universe u

variable {G H L M Z : Type*} {X V : Type u}
  [Group G] [TopologicalSpace G] [Group H] [LieRing L] [LieAlgebra ℂ L] [Group Z]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup V] [Module ℂ V] [AddCommGroup M] [Module ℂ M]
  {σG : Representation ℂ G X} (σK : Representation ℂ H X) (σL : L →ₗ⁅ℂ⁆ Module.End ℂ X)
  (hK : ∀ g k, σG g * σK k = σK k * σG g)
  (hL : ∀ g x, σG g * σL x = σL x * σG g)
  {τG : Representation ℂ G V} (τK : Representation ℂ H V) (τL : L →ₗ⁅ℂ⁆ Module.End ℂ V)
  (h'K : ∀ g k, τG g * τK k = τK k * τG g)
  (h'L : ∀ g x, τG g * τL x = τL x * τG g)
  (f : X →ₗ[ℂ] V)
  (hfG : ∀ g v, f (σG g v) = τG g (f v))
  (hfK : ∀ k v, f (σK k v) = τK k (f v))
  (hfL : ∀ x v, f (σL x v) = τL x (f v))
  (P : HarishChandraPair H L) (ξK : Representation ℂ H M) (ξL : L →ₗ⁅ℂ⁆ Module.End ℂ M)

local notation "levelIntertwiner" =>
  fixedLevelIntertwiner (σG := σG) (τG := τG) σK σL hK hL τK τL h'K h'L f hfG hfK hfL

private theorem isIso_levelTensorCohomologyPresheafMap_app_of_character
    (z : Z →* H) (χ : Z →* ℂˣ) (i : ℕ) (U : (CompactOpenLevel G)ᵒᵖ)
    (hinj : Function.Injective (levelIntertwiner U.unop.subgroup).1)
    (hrange : ∀ v ∈
        characterVectors ((fixedLevelGroupAction (σG := τG) U.unop.subgroup τK h'K).comp z) χ,
      v ∈ LinearMap.range (levelIntertwiner U.unop.subgroup).1)
    (had : ∀ a x, P.ad (z a) x = x) (hξ : ∀ a e, ξK (z a) e = (↑((χ a)⁻¹) : ℂ) • e) :
    IsIso ((levelTensorCohomologyPresheafMap (σG := σG) (τG := τG)
      σK σL hK hL τK τL h'K h'L f hfG hfK hfL P ξK ξL i).app U) :=
  isIso_levelTensorCohomologyPresheafMap_app (σG := σG) (τG := τG)
    σK σL hK hL τK τL h'K h'L f hfG hfK hfL P ξK ξL i U
    (cohomologyMap_tensorRight_bijective
      (ρX := fixedLevelGroupAction (σG := σG) U.unop.subgroup σK hK)
      (πX := fixedLevelLieAction (σG := σG) U.unop.subgroup σL hL)
      (ρ := fixedLevelGroupAction (σG := τG) U.unop.subgroup τK h'K)
      (π := fixedLevelLieAction (σG := τG) U.unop.subgroup τL h'L)
      z χ P ξK ξL (levelIntertwiner U.unop.subgroup) hinj hrange had hξ i)

end CentralCharacterComparison

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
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

local notation "z" => D.positiveRealScalarStabilizer C
local notation "hz" => D.positiveRealScalarStabilizer_commute C
local notation "had" => D.positiveRealScalarStabilizer_ad C
local notation "P" => D.archimedeanPair C
local notation "σ" => D.rationalKAction C
local notation "πsm" => D.rationalLie C
local notation "hK" => D.rationalFiniteAction_rationalKAction C
local notation "hL" => D.rationalFiniteAction_rationalLie C
local notation "Characters" => positiveRealScalars →* ℂˣ

section Complex

variable [Algebra K ℂ]

local notation "σχ" χ => D.rationalCharacterKAction C z χ hz
local notation "πχ" χ => D.rationalCharacterLieAction C z χ had
local notation "hKχ" χ => D.rationalCharacterFiniteAction_commute_k C z χ hz
local notation "hLχ" χ => D.rationalCharacterFiniteAction_commute_lie C z χ had
local notation "ξK" => D.coefficientKRepresentation C ρ
local notation "ξL" => D.coefficientLie ρ
local notation "ξKχ" χ => D.coefficientCharacterKAction C z χ⁻¹ hz ρ
local notation "ξLχ" χ => D.coefficientCharacterLieAction C z χ⁻¹ had ρ
local notation "Levels" => (CompactOpenLevel D.rationalInvolution.FiniteAdelicPoints)ᵒᵖ

private abbrev smoothLevelAtCoefficientCharacter (χ : Characters) (i : ℕ) :
    Levels ⥤ ModuleCat ℂ :=
  levelTensorCohomologyPresheaf
    (W := D.rationalSmoothFunctions) (E := D.coefficientCharacterVectors C z χ⁻¹ ρ)
    (L := D.complexLieAlgebra) (σG := D.rationalFiniteAction)
    σ πsm hK hL P (ξKχ χ) (ξLχ χ) i

set_option maxHeartbeats 2000000 in
private def automorphicToSmoothCharacterLevel (χ : Characters) (i : ℕ) :=
  levelTensorCohomologyPresheafMap
    (W := D.automorphicCharacterForms C z χ) (V := D.rationalCharacterFunctions C z χ)
    (E := D.coefficientCharacterVectors C z χ⁻¹ ρ) (L := D.complexLieAlgebra)
    (σG := D.automorphicCharacterFiniteAction C z χ)
    (τG := D.rationalCharacterFiniteAction C z χ)
    (D.automorphicCharacterKAction C z χ hz) (D.automorphicCharacterLieAction C z χ had)
    (D.automorphicCharacterFiniteAction_commute_k C z χ hz)
    (D.automorphicCharacterFiniteAction_commute_lie C z χ had)
    (σχ χ) (πχ χ) (hKχ χ) (hLχ χ)
    (D.automorphicToRationalCharacter C z χ)
    (D.automorphicToRationalCharacter_finiteAction C z χ)
    (D.automorphicToRationalCharacter_kAction C z χ hz)
    (D.automorphicToRationalCharacter_lieAction C z χ had)
    P (ξKχ χ) (ξLχ χ) i

set_option maxHeartbeats 2000000 in
private def smoothCharacterLevelInclusion (χ : Characters) (i : ℕ) :=
  levelTensorCohomologyPresheafMap
    (W := D.rationalCharacterFunctions C z χ) (V := D.rationalSmoothFunctions)
    (E := D.coefficientCharacterVectors C z χ⁻¹ ρ) (L := D.complexLieAlgebra)
    (σG := D.rationalCharacterFiniteAction C z χ) (τG := D.rationalFiniteAction)
    (σχ χ) (πχ χ) (hKχ χ) (hLχ χ) σ πsm hK hL
    (D.rationalCharacterFunctions C z χ).subtype (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) P (ξKχ χ) (ξLχ χ) i

private abbrev smoothCharacterFixedLevelInclusion (χ : Characters) (U : Levels) :=
  fixedLevelIntertwiner
    (W := D.rationalCharacterFunctions C z χ) (V := D.rationalSmoothFunctions)
    (L := D.complexLieAlgebra)
    (σG := D.rationalCharacterFiniteAction C z χ) (τG := D.rationalFiniteAction)
    (σχ χ) (πχ χ) (hKχ χ) (hLχ χ) σ πsm hK hL
    (D.rationalCharacterFunctions C z χ).subtype (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) U.unop.subgroup

omit [Module.Finite ℚ A] in
private theorem smoothCharacterFixedLevelInclusion_injective (χ : Characters) (U : Levels) :
    Function.Injective (smoothCharacterFixedLevelInclusion D C χ U).1 := by
  intro a b hab
  have h := congrArg Subtype.val hab
  change a.1.1 = b.1.1 at h
  exact Subtype.ext (Subtype.ext h)

omit [Module.Finite ℚ A] in
private theorem characterVectors_mem_range_smoothCharacterFixedLevelInclusion
    (χ : Characters) (U : Levels) :
    ∀ v ∈ characterVectors ((fixedLevelGroupAction U.unop.subgroup σ hK).comp z) χ,
      v ∈ LinearMap.range (smoothCharacterFixedLevelInclusion D C χ U).1 := by
  intro v hv
  have hvχ : v.1 ∈ D.rationalCharacterFunctions C z χ := fun a => congrArg Subtype.val (hv a)
  let w : D.rationalCharacterFunctions C z χ := ⟨v.1, hvχ⟩
  have hw : w ∈ fixedVectors (D.rationalCharacterFiniteAction C z χ) U.unop.subgroup :=
    fun u => Subtype.ext (v.2 u)
  exact ⟨⟨w, hw⟩, Subtype.ext rfl⟩

omit [Module.Finite ℚ A] in
set_option maxHeartbeats 600000 in
private theorem smoothCharacterLevelInclusion_isIso_app (χ : Characters) (i : ℕ) (U : Levels) :
    IsIso ((smoothCharacterLevelInclusion D C ρ χ i).app U) := by
  refine isIso_levelTensorCohomologyPresheafMap_app_of_character
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ z χ i U ?_ ?_ ?_ ?_
  · exact smoothCharacterFixedLevelInclusion_injective D C χ U
  · exact characterVectors_mem_range_smoothCharacterFixedLevelInclusion D C χ U
  · exact had
  · exact fun a e => Subtype.ext (e.2 a)

private def coefficientCharacterLevelInclusion (χ : Characters) (i : ℕ) :
    smoothLevelAtCoefficientCharacter D C ρ χ i ⟶ cmHarrisSmoothLevelCohomology D C ρ i :=
  levelTensorCohomologyCharacterInclusion σ πsm hK hL P ξK ξL z χ⁻¹
    (fun a k => by rw [← map_mul, ← map_mul, (hz a k).eq])
    (D.coefficientCentralKAction_commute_lie C z had ρ) i

variable [IsCMField F] [IsScalarTower ℚ F A] [Module.Finite K W]

set_option maxHeartbeats 1000000 in
/-- The natural isomorphism from automorphic to smooth relative cohomology on small CM levels,
given the fixed-character comparison for each compact open level. -/
def cmHarrisAutomorphicSmoothLevelIso (h : CMHarrisAutomorphicSmoothLevelStatement D C ρ)
    (hdiv : D.IsDivision) (i : ℕ) :
    cmHarrisAutomorphicLevelCohomology D C ρ i ≅
      (cmHarrisInverseOppositeLevel D).op ⋙ cmHarrisSmoothLevelCohomology D C ρ i := by
  let level := (cmHarrisInverseOppositeLevel D).op
  let α (χ : Characters) := automorphicToSmoothCharacterLevel D C ρ χ i
  let β (χ : Characters) := smoothCharacterLevelInclusion D C ρ χ i
  haveI (χ : Characters) (U : Levels) : IsIso ((α χ).app U) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (h hdiv χ U.unop i)
  haveI (χ : Characters) (U : Levels) : IsIso ((β χ).app U) :=
    smoothCharacterLevelInclusion_isIso_app D C ρ χ i U
  haveI (χ : Characters) : IsIso (α χ) := NatIso.isIso_of_isIso_app (α χ)
  haveI (χ : Characters) : IsIso (β χ) := NatIso.isIso_of_isIso_app (β χ)
  let desc := directSumPresheafDesc fun χ : Characters =>
    Functor.whiskerLeft level (coefficientCharacterLevelInclusion D C ρ χ i)
  haveI (U : (SmallCMLevel D)ᵒᵖ) : IsIso (desc.app U) := by
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    let T := (level.obj U).unop.subgroup
    exact tensorCharacterSum_bijective P (ρ := fixedLevelGroupAction T σ hK)
      (π := fixedLevelLieAction T πsm hL) ξK ξL z
      (fun a k => by rw [← map_mul, ← map_mul, (hz a k).eq])
      (D.coefficientCentralKAction_commute_lie C z had ρ)
      (fun χ : Characters => χ⁻¹) (cmHarrisCoefficientCharacterInternal D C ρ) i
  haveI : IsIso desc := NatIso.isIso_of_isIso_app desc
  exact (directSumPresheafIso fun χ : Characters =>
    Functor.isoWhiskerLeft level (asIso (α χ) ≪≫ asIso (β χ))) ≪≫ asIso desc

end Complex

/-- The comparison with smooth cohomology and the fixed-character automorphic comparison
together imply Matsushima's formula at each small CM level. -/
theorem cmHarrisBettiLevelMatsushima_of_comparisons
    [IsCMField F] [IsScalarTower ℚ F A] [Module.Finite K W]
    (hBetti : CMHarrisBettiSmoothLevelStatement D C ρ)
    (hAuto : CMHarrisAutomorphicSmoothLevelStatement D C ρ) :
    CMHarrisBettiLevelMatsushimaStatement D C ρ := by
  intro hdiv _ i
  obtain ⟨e⟩ := hBetti hdiv i
  exact ⟨e ≪≫ (cmHarrisAutomorphicSmoothLevelIso D C ρ hAuto hdiv i).symm⟩

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
