import Langlands.Shimura.PEL.HarrisTaylorCMArchimedeanSmoothComparison
import Langlands.Shimura.PEL.HarrisTaylorCMCompactComponentsProof
import Langlands.Shimura.PEL.HarrisTaylorCMSmallLevelTowerAdmissible
import Langlands.Shimura.Unitary.FiniteAdelicCompactOpenLevels
import Langlands.Shimura.LevelHeckeCompose

/-! # The automorphic-to-smooth comparison at every compact open level -/

noncomputable section

open NumberField _root_.Algebra
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 120000

namespace Langlands.Shimura.LevelHecke

open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair

attribute [local instance 100] LieRing.ofAssociativeRing

universe uW

variable {G K L E : Type*} {W V : Type uW} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [Group K] [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]
  {σG : Representation ℂ G W} (σK : Representation ℂ K W) (σL : L →ₗ⁅ℂ⁆ Module.End ℂ W)
  (hK : ∀ g k, σG g * σK k = σK k * σG g)
  (hL : ∀ g x, σG g * σL x = σL x * σG g)

/-- The identity double-coset operator between levels commutes with the pair actions. -/
private def fixedLevelHeckeAtOne (U U' : CompactOpenLevel G) (c : ℂ) :
    coefficientIntertwiners
      (fixedLevelGroupAction U.subgroup σK hK) (fixedLevelLieAction U.subgroup σL hL)
      (fixedLevelGroupAction U'.subgroup σK hK) (fixedLevelLieAction U'.subgroup σL hL) :=
  c • ⟨heckeOperator σG U' U 1, mem_coefficientIntertwiners.mpr
    ⟨fun k w => by
        let e : σG.IntertwiningMap σG := ⟨σK k, fun g => (hK g k).symm⟩
        exact (LinearMap.congr_fun (fixedVectorsMap_heckeOperator U' U (1 : G) e) w).symm,
      fun x w => by
        let e : σG.IntertwiningMap σG := ⟨σL x, fun g => (hL g x).symm⟩
        exact (LinearMap.congr_fun (fixedVectorsMap_heckeOperator U' U (1 : G) e) w).symm⟩⟩

variable (P : HarishChandraPair K L) (ξK : Representation ℂ K E) (ξL : L →ₗ⁅ℂ⁆ Module.End ℂ E)
  (q : ℕ)

local notation "T" => tensorRightCoefficientIntertwiners ξK ξL

private abbrev fixedLevelHeckeCohomologyAtOne (U U' : CompactOpenLevel G) (c : ℂ) :=
  P.cohomologyMap (T (fixedLevelHeckeAtOne σK σL hK hL U U' c)) q

/-- The trace divided by the subgroup index is a left inverse to level refinement. -/
private theorem fixedLevelHeckeCohomology_leftInverse (U U' : CompactOpenLevel G)
    (h : U'.subgroup ≤ U.subgroup) :
    Function.LeftInverse
      (fixedLevelHeckeCohomologyAtOne σK σL hK hL P ξK ξL q U' U
        (U'.subgroup.relIndex U.subgroup : ℂ)⁻¹)
      (fixedLevelHeckeCohomologyAtOne σK σL hK hL P ξK ξL q U U' 1) := by
  let c : ℂ := U'.subgroup.relIndex U.subgroup
  let a := fixedLevelHeckeAtOne σK σL hK hL U U' 1
  let b := fixedLevelHeckeAtOne σK σL hK hL U' U c⁻¹
  have hindex : U'.subgroup.relIndex U.subgroup ≠ 0 := by
    rw [← card_heckeCosets_one, Nat.card_eq_fintype_card]
    exact Fintype.card_ne_zero
  have hc : c ≠ 0 := Nat.cast_ne_zero.mpr hindex
  have hcoeff : b.1.comp a.1 = LinearMap.id := by
    change (c⁻¹ • heckeOperator σG U U' 1).comp (1 • heckeOperator σG U' U 1) = _
    rw [one_smul, LinearMap.smul_comp, heckeOperator_trace_comp_inclusion σG h,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have ht := tensorRightCoefficientIntertwiners_retraction ξK ξL a b hcoeff
  have he : coefficientIntertwinersComp (T a) (T b) = coefficientIntertwinersId _ _ :=
    Subtype.ext ht
  have hcomp := P.cohomologyMap_comp (T a) (T b) q
  rw [he, cohomologyMap_id] at hcomp
  intro x
  exact (LinearMap.congr_fun hcomp x).symm

variable {τG : Representation ℂ G V}
  (τK : Representation ℂ K V) (τL : L →ₗ⁅ℂ⁆ Module.End ℂ V)
  (h'K : ∀ g k, τG g * τK k = τK k * τG g)
  (h'L : ∀ g x, τG g * τL x = τL x * τG g)
  (f : W →ₗ[ℂ] V) (hfG : ∀ g w, f (σG g w) = τG g (f w))
  (hfK : ∀ k w, f (σK k w) = τK k (f w))
  (hfL : ∀ x w, f (σL x w) = τL x (f w))

local notation "Φ" => fixedLevelIntertwiner σK σL hK hL τK τL h'K h'L f hfG hfK hfL
local notation "F" =>
  fixedLevelIntertwinerCohomology σK σL hK hL τK τL h'K h'L f hfG hfK hfL P ξK ξL q
local notation "Hσ" => fixedLevelHeckeCohomologyAtOne σK σL hK hL P ξK ξL q
local notation "Hτ" => fixedLevelHeckeCohomologyAtOne τK τL h'K h'L P ξK ξL q

private theorem fixedLevelHeckeCohomology_natural (U U' : CompactOpenLevel G) (c : ℂ) :
    (F U'.subgroup).comp (Hσ U U' c) = (Hτ U U' c).comp (F U.subgroup) := by
  let e : σG.IntertwiningMap τG := ⟨f, fun g => LinearMap.ext (hfG g)⟩
  let a := fixedLevelHeckeAtOne σK σL hK hL U U' c
  let b := fixedLevelHeckeAtOne τK τL h'K h'L U U' c
  have hcoeff : coefficientIntertwinersComp (T a) (T (Φ U'.subgroup)) =
      coefficientIntertwinersComp (T (Φ U.subgroup)) (T b) := by
    apply Subtype.ext
    apply TensorProduct.ext'
    intro w v
    simp only [coefficientIntertwinersComp, LinearMap.comp_apply,
      tensorRightCoefficientIntertwiners_apply_tmul]
    congr 1
    change fixedVectorsMap e U'.subgroup (c • heckeOperator σG U' U 1 w) =
      c • heckeOperator τG U' U 1 (fixedVectorsMap e U.subgroup w)
    rw [map_smul]
    exact congrArg (c • ·) (LinearMap.congr_fun (fixedVectorsMap_heckeOperator U' U (1 : G) e) w)
  change (P.cohomologyMap (T (Φ U'.subgroup)) q).comp (P.cohomologyMap (T a) q) =
    (P.cohomologyMap (T b) q).comp (P.cohomologyMap (T (Φ U.subgroup)) q)
  rw [← cohomologyMap_comp, ← cohomologyMap_comp, hcoeff]

/-- Bijectivity of a comparison induced by an intertwiner descends to a larger level. -/
private theorem fixedLevelIntertwinerCohomology_bijective_of_le (U U' : CompactOpenLevel G)
    (h : U'.subgroup ≤ U.subgroup) (hfine : Function.Bijective (F U'.subgroup)) :
    Function.Bijective (F U.subgroup) := by
  let c := (U'.subgroup.relIndex U.subgroup : ℂ)⁻¹
  have hi := fixedLevelHeckeCohomology_natural σK σL hK hL P ξK ξL q
    τK τL h'K h'L f hfG hfK hfL U U' 1
  have hr := fixedLevelHeckeCohomology_natural σK σL hK hL P ξK ξL q
    τK τL h'K h'L f hfG hfK hfL U' U c
  have hσ := fixedLevelHeckeCohomology_leftInverse σK σL hK hL P ξK ξL q U U' h
  have hτ := fixedLevelHeckeCohomology_leftInverse τK τL h'K h'L P ξK ξL q U U' h
  constructor
  · intro x y heq
    have he := congrArg (fun z => Hτ U U' 1 z) heq
    exact hσ.injective (hfine.injective ((LinearMap.congr_fun hi x).trans
      (he.trans (LinearMap.congr_fun hi y).symm)))
  · intro y
    obtain ⟨x, hx⟩ := hfine.surjective (Hτ U U' 1 y)
    refine ⟨Hσ U' U c x, ?_⟩
    exact (LinearMap.congr_fun hr x).trans
      ((congrArg (fun z => Hτ U' U c z) hx).trans (hτ y))

end Langlands.Shimura.LevelHecke

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open CompactOpenLevel AlgebraInvolution LevelHecke KottwitzReal

attribute [local instance high] Field.instIsLocalRing
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] cmHarrisCochainFintypeEmb cmHarrisCochainCharacterFormsAddCommGroup
  cmHarrisCochainFormsAddCommGroup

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
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)

set_option maxHeartbeats 8000000 in
/-- For division data, the fixed-character inclusion induces a bijection on relative
cohomology at every compact open finite-adelic level. -/
theorem cmHarrisAutomorphicSmoothLevel [IsScalarTower E F A] [Module.Finite K W] :
    CMHarrisAutomorphicSmoothLevelStatement D C ρ := by
  intro hdiv _ χ U q
  have : IsCMField F := IsCMField.ofCMExtension E F
  have : Module.Finite ℚ A := D.finite_rat
  have := D.nonempty_smallLevelCategory
  obtain ⟨U', hU'⟩ := SmallLevelGaloisTower.exists_inverseOpposite_le
    (σ := D.rationalInvolution) U.subgroup U.openSubgroup.isOpen
  obtain ⟨S⟩ := cmHarrisCompactComponents D C U' hdiv
  have hfine := cmHarrisArchimedeanSmoothComparison D C ρ χ S q
  let z := D.positiveRealScalarStabilizer C
  let hz := D.positiveRealScalarStabilizer_commute C
  let had := D.positiveRealScalarStabilizer_ad C
  have descend := fixedLevelIntertwinerCohomology_bijective_of_le
    (G := D.rationalInvolution.FiniteAdelicPoints)
    (K := D.archimedeanCentralizer C) (L := D.complexLieAlgebra)
    (W := D.automorphicCharacterForms C z χ) (V := D.rationalCharacterFunctions C z χ)
    (E := D.coefficientCharacterVectors C z χ⁻¹ ρ)
    (σG := D.automorphicCharacterFiniteAction C z χ)
    (τG := D.rationalCharacterFiniteAction C z χ)
    (D.automorphicCharacterKAction C z χ hz)
    (D.automorphicCharacterLieAction C z χ had)
    (D.automorphicCharacterFiniteAction_commute_k C z χ hz)
    (D.automorphicCharacterFiniteAction_commute_lie C z χ had)
    (D.archimedeanPair C)
    (D.coefficientCharacterKAction C z χ⁻¹ hz ρ)
    (D.coefficientCharacterLieAction C z χ⁻¹ had ρ) q
    (D.rationalCharacterKAction C z χ hz)
    (D.rationalCharacterLieAction C z χ had)
    (D.rationalCharacterFiniteAction_commute_k C z χ hz)
    (D.rationalCharacterFiniteAction_commute_lie C z χ had)
    (D.automorphicToRationalCharacter C z χ)
    (D.automorphicToRationalCharacter_finiteAction C z χ)
    (D.automorphicToRationalCharacter_kAction C z χ hz)
    (D.automorphicToRationalCharacter_lieAction C z χ had)
    U (inverseOpposite U'.obj) hU'
  exact descend hfine

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
