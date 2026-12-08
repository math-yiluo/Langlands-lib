import Langlands.Shimura.PEL.HarrisCMAutomorphicSmoothLevelProof
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzAutomorphicFiniteSupport
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzSmoothLevelFiniteVectors

/-! # Comparison of automorphic and compact-finite smooth summands -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open NumberField MeasureTheory Set
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.QuotientIntegration Langlands.TraceFormula
open scoped Classical TensorProduct

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open CompactOpenLevel KottwitzGlobal KottwitzReal

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem cohomologyMap_tensorRight_comp {K₀ L₀ V₀ V₁ V₂ B : Type*}
    [Group K₀] [LieRing L₀] [LieAlgebra ℂ L₀]
    [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup V₁] [Module ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂] [AddCommGroup B] [Module ℂ B]
    (pair : HarishChandraPair K₀ L₀)
    {κ₀ : Representation ℂ K₀ V₀} {δ₀ : L₀ →ₗ⁅ℂ⁆ Module.End ℂ V₀}
    {κ₁ : Representation ℂ K₀ V₁} {δ₁ : L₀ →ₗ⁅ℂ⁆ Module.End ℂ V₁}
    {κ₂ : Representation ℂ K₀ V₂} {δ₂ : L₀ →ₗ⁅ℂ⁆ Module.End ℂ V₂}
    (κB : Representation ℂ K₀ B) (δB : L₀ →ₗ⁅ℂ⁆ Module.End ℂ B)
    (f : coefficientIntertwiners κ₀ δ₀ κ₁ δ₁) (g : coefficientIntertwiners κ₁ δ₁ κ₂ δ₂)
    (i : ℕ) :
    pair.cohomologyMap
        (tensorRightCoefficientIntertwiners κB δB (coefficientIntertwinersComp f g)) i =
      (pair.cohomologyMap (tensorRightCoefficientIntertwiners κB δB g) i).comp
        (pair.cohomologyMap (tensorRightCoefficientIntertwiners κB δB f) i) := by
  rw [← pair.cohomologyMap_comp]
  congr 1
  apply Subtype.ext
  apply TensorProduct.ext'
  intro v b
  rfl

private theorem cohomologyMap_tensorRight_bijective_of_comp {K₀ L₀ V₀ V₁ V₂ B : Type*}
    [Group K₀] [LieRing L₀] [LieAlgebra ℂ L₀]
    [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup V₁] [Module ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂] [AddCommGroup B] [Module ℂ B]
    (pair : HarishChandraPair K₀ L₀)
    {κ₀ : Representation ℂ K₀ V₀} {δ₀ : L₀ →ₗ⁅ℂ⁆ Module.End ℂ V₀}
    {κ₁ : Representation ℂ K₀ V₁} {δ₁ : L₀ →ₗ⁅ℂ⁆ Module.End ℂ V₁}
    {κ₂ : Representation ℂ K₀ V₂} {δ₂ : L₀ →ₗ⁅ℂ⁆ Module.End ℂ V₂}
    (κB : Representation ℂ K₀ B) (δB : L₀ →ₗ⁅ℂ⁆ Module.End ℂ B)
    (f : coefficientIntertwiners κ₀ δ₀ κ₁ δ₁) (g : coefficientIntertwiners κ₁ δ₁ κ₂ δ₂) (i : ℕ)
    (hg : Function.Injective (pair.cohomologyMap (tensorRightCoefficientIntertwiners κB δB g) i))
    (hgf : Function.Bijective (pair.cohomologyMap
      (tensorRightCoefficientIntertwiners κB δB (coefficientIntertwinersComp f g)) i)) :
    Function.Bijective (pair.cohomologyMap (tensorRightCoefficientIntertwiners κB δB f) i) := by
  rw [cohomologyMap_tensorRight_comp] at hgf
  let gH := pair.cohomologyMap (tensorRightCoefficientIntertwiners κB δB g) i
  refine ⟨fun _ _ hxy => hgf.1 (congrArg gH hxy), ?_⟩
  intro y
  obtain ⟨x, hx⟩ := hgf.2 (gH y)
  exact ⟨x, hg hx⟩

section Retractions

variable {K₀ L₀ V₀ V₁ N₀ N₁ B : Type*} [Group K₀] [LieRing L₀] [LieAlgebra ℂ L₀]
  [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup V₁] [Module ℂ V₁]
  [AddCommGroup N₀] [Module ℂ N₀] [AddCommGroup N₁] [Module ℂ N₁] [AddCommGroup B] [Module ℂ B]
  (pair : HarishChandraPair K₀ L₀)
  {κ₀ : Representation ℂ K₀ V₀} {δ₀ : L₀ →ₗ⁅ℂ⁆ Module.End ℂ V₀}
  {κ₁ : Representation ℂ K₀ V₁} {δ₁ : L₀ →ₗ⁅ℂ⁆ Module.End ℂ V₁}
  {κ₂ : Representation ℂ K₀ N₀} {δ₂ : L₀ →ₗ⁅ℂ⁆ Module.End ℂ N₀}
  {κ₃ : Representation ℂ K₀ N₁} {δ₃ : L₀ →ₗ⁅ℂ⁆ Module.End ℂ N₁}
  (κB : Representation ℂ K₀ B) (δB : L₀ →ₗ⁅ℂ⁆ Module.End ℂ B) (i : ℕ)

local notation "Hmap[" T "]" => pair.cohomologyMap (tensorRightCoefficientIntertwiners κB δB T) i

private theorem cohomologyMap_tensorRight_bijective_of_retractions
    (f : coefficientIntertwiners κ₀ δ₀ κ₁ δ₁) (fN : coefficientIntertwiners κ₂ δ₂ κ₃ δ₃)
    (inc₀ : coefficientIntertwiners κ₂ δ₂ κ₀ δ₀) (pr₀ : coefficientIntertwiners κ₀ δ₀ κ₂ δ₂)
    (inc₁ : coefficientIntertwiners κ₃ δ₃ κ₁ δ₁) (pr₁ : coefficientIntertwiners κ₁ δ₁ κ₃ δ₃)
    (h₀ : pr₀.val.comp inc₀.val = LinearMap.id) (h₁ : pr₁.val.comp inc₁.val = LinearMap.id)
    (hinc : coefficientIntertwinersComp inc₀ f = coefficientIntertwinersComp fN inc₁)
    (hpr : coefficientIntertwinersComp f pr₁ = coefficientIntertwinersComp pr₀ fN)
    (hf : Function.Bijective Hmap[f]) :
    Function.Bijective Hmap[fN] := by
  have hI : Function.Injective Hmap[inc₀] :=
    pair.cohomologyMap_injective_of_retraction
      (tensorRightCoefficientIntertwiners κB δB inc₀) (tensorRightCoefficientIntertwiners κB δB pr₀)
      (tensorRightCoefficientIntertwiners_retraction κB δB inc₀ pr₀ h₀) i
  have hF : Hmap[pr₁].comp Hmap[inc₁] = LinearMap.id := by
    rw [← pair.cohomologyMap_comp]
    have h := tensorRightCoefficientIntertwiners_retraction κB δB inc₁ pr₁ h₁
    rw [show coefficientIntertwinersComp (tensorRightCoefficientIntertwiners κB δB inc₁)
      (tensorRightCoefficientIntertwiners κB δB pr₁) = coefficientIntertwinersId _ _ from Subtype.ext h]
    exact pair.cohomologyMap_id i
  have hcohinc : Hmap[f].comp Hmap[inc₀] = Hmap[inc₁].comp Hmap[fN] := by
    rw [← cohomologyMap_tensorRight_comp, ← cohomologyMap_tensorRight_comp, hinc]
  have hcohpr : Hmap[pr₁].comp Hmap[f] = Hmap[fN].comp Hmap[pr₀] := by
    rw [← cohomologyMap_tensorRight_comp, ← cohomologyMap_tensorRight_comp, hpr]
  constructor
  · intro x y heq
    apply hI
    apply hf.1
    change (Hmap[f].comp Hmap[inc₀]) x = (Hmap[f].comp Hmap[inc₀]) y
    rw [hcohinc, LinearMap.comp_apply, LinearMap.comp_apply, heq]
  · intro y
    obtain ⟨x, hx⟩ := hf.2 (Hmap[inc₁] y)
    refine ⟨Hmap[pr₀] x, ?_⟩
    change (Hmap[fN].comp Hmap[pr₀]) x = y
    rw [← hcohpr, LinearMap.comp_apply, hx, ← LinearMap.comp_apply, hF, LinearMap.id_apply]

end Retractions

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [_root_.Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [_root_.Algebra.IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E (algebraMap L F) τ₀))
  (U : SmallCMLevel D)
  (χ : Subgroup.center (AlgebraInvolution.Points D.rationalInvolution ℝ) →* ℂˣ)

local notation "σ" => D.rationalInvolution
local notation "Gf" => AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution
local notation "H" => QuotientPoints D.rationalInvolution
local notation "Λ" => rationalSubgroup D.rationalInvolution
local notation "Q" => LeftQuotient (rationalSubgroup D.rationalInvolution)
local notation "J" => (inverseOpposite U.obj).openSubgroup
local notation "hJ" => (inverseOpposite U.obj).isCompact
local notation "z" => D.positiveRealScalarStabilizer C
local notation "χ₊" => D.kottwitzPositiveScalarCharacter χ
local notation "Auto" => D.automorphicCharacterForms C z χ₊
local notation "Form" => D.rationalCharacterFunctions C z χ₊
local notation "πa" => D.automorphicCharacterFiniteAction C z χ₊
local notation "AutoLevel" => Langlands.fixedVectors (R := ℂ) (V := Auto) πa (J).toSubgroup
local notation "Level" => CMHarrisSmoothLevel D C χ₊ (J).toSubgroup
local notation "Ffin" => (cmHarrisSmoothLevelFinite D C χ J).toSubmodule

private local instance : AddCommGroup AutoLevel := @Submodule.addCommGroup ℂ Auto _ _ _ (AutoLevel)
private local instance : Module ℂ AutoLevel := @Submodule.module ℂ Auto _ _ _ (AutoLevel)
private local instance : AddCommGroup Level := @Submodule.addCommGroup ℂ Form _ _ _ (Level)
private local instance : Module ℂ Level := @Submodule.module ℂ Form _ _ _ (Level)
private local instance : AddCommGroup Ffin := @Submodule.addCommGroup ℂ Level _ _ _ Ffin
private local instance : Module ℂ Ffin := @Submodule.module ℂ Level _ _ _ Ffin

local notation "κa" =>
  D.automorphicCharacterLevelKAction C z χ₊ (D.positiveRealScalarStabilizer_commute C) (J).toSubgroup
local notation "δa" =>
  D.automorphicCharacterLevelLieAction C z χ₊ (D.positiveRealScalarStabilizer_ad C) (J).toSubgroup
local notation "κ" => cmHarrisSmoothLevelKAction D C χ₊ (J).toSubgroup
local notation "δ" => cmHarrisSmoothLevelLieAction D C χ₊ (J).toSubgroup
local notation "κfin" => (cmHarrisSmoothLevelFinite D C χ J).toRepresentation
local notation "δfin" => cmHarrisSmoothLevelFiniteLie D C χ J
local notation "Pair" => D.archimedeanPair C

attribute [local instance high] Langlands.BaseChange.leftQuotientMeasurableSpace
attribute [local instance] Langlands.BaseChange.leftQuotient_borelSpace

private local instance : MeasurableSpace Gf := borel Gf
private local instance : BorelSpace Gf := ⟨rfl⟩

variable (μH : Measure (QuotientPoints D.rationalInvolution))
  (ν : Measure (LeftQuotient (rationalSubgroup D.rationalInvolution)))
  (hν : IsCompatible (rationalSubgroup D.rationalInvolution) μH Measure.count ν)
  [CompactSpace (LeftQuotient (rationalSubgroup D.rationalInvolution))]
  [IsFiniteMeasure ν] [ν.IsOpenPosMeasure]

local notation "j" => smoothLevelL2 D C χ J hJ ν
local notation "jfin" => cmHarrisSmoothLevelFiniteL2 D C χ J hJ ν
local notation "Kact" => D.kottwitzQuotientCompactRepresentation C χ ν hν.right_invariant

/-- Fixed-level automorphic functions included in the compact-finite smooth space. -/
def cmHarrisAutomorphicToSmoothLevelFinite : coefficientIntertwiners κa δa κfin δfin := by
  let t : AutoLevel →ₗ[ℂ] Level := automorphicLevelToSmoothLevel D C χ J
  let I := smoothLevelL2CompactIntertwiner D C χ J hJ ν hν.right_invariant
  have hI : Function.Injective I := smoothLevelL2_injective D C χ J hJ ν
  have ht (φ : AutoLevel) : t φ ∈ Ffin := by
    have h : FiniteVectors.IsFiniteVector Kact (I (t φ)) := by
      change FiniteVectors.IsFiniteVector Kact (j (t φ))
      rw [smoothLevelL2_automorphicLevelToSmoothLevel]
      exact isFiniteVector_kottwitzAutomorphicL2 D C χ ν μH hν φ.val
    exact (FiniteVectors.isFiniteVector_map_iff I hI (t φ)).mp h
  exact ⟨t.codRestrict Ffin ht, mem_coefficientIntertwiners.mpr ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩

local notation "M" => cmHarrisAutomorphicToSmoothLevelFinite D C U χ μH ν hν

omit [IsCMField F] in
theorem cmHarrisAutomorphicToSmoothLevelFinite_L2 (φ : AutoLevel) :
    jfin ((M).val φ) = D.kottwitzAutomorphicL2 C χ ν φ.val :=
  smoothLevelL2_automorphicLevelToSmoothLevel D C χ J hJ ν φ

section LevelCohomology

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)

local notation "κχ" =>
  D.coefficientCharacterKAction C z χ₊⁻¹ (D.positiveRealScalarStabilizer_commute C) ρ
local notation "δχ" =>
  D.coefficientCharacterLieAction C z χ₊⁻¹ (D.positiveRealScalarStabilizer_ad C) ρ

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 320000 in
omit [IsCMField F] in
/-- For division data, the compact-finite smooth inclusion computes the automorphic
relative cohomology at the finite level and positive-scalar character. -/
theorem cmHarrisAutomorphicToSmoothLevelFiniteCohomology_bijective (hD : D.IsDivision) (i : ℕ) :
    Function.Bijective ((Pair).cohomologyMap (tensorRightCoefficientIntertwiners κχ δχ M) i) := by
  refine cohomologyMap_tensorRight_bijective_of_comp (Pair) κχ δχ M
    (cmHarrisSmoothLevelFiniteInclusion D C χ J) i ?_ ?_
  · exact (cmHarrisSmoothLevelFiniteCohomologyEquiv D C χ J κχ δχ i).injective
  · cases n with
    | zero => exact (Nat.not_lt_zero 1 D.rank_gt_one).elim
    | succ r =>
      exact cmHarrisAutomorphicSmoothLevel D C ρ hD
        (D.kottwitzPositiveScalarCharacter χ) (inverseOpposite U.obj) i

end LevelCohomology

variable [T2Space (QuotientPoints D.rationalInvolution)]
  [DiscreteTopology (rationalSubgroup D.rationalInvolution)]
  [SecondCountableTopology (AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution)]
  [LocallyCompactSpace (AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution)]
  (S : QuotientSpectrum D.rationalInvolution μH ν hν) (P : S.summands) (hχ : Continuous χ)
  (hsm : ∀ P : S.summands, HasMultiplierOneSmoothImages D C
    (multiplierOneMatrixAction D C
      (quotientLevelSummandRealAction D.rationalInvolution μH ν hν S P (inverseOpposite U.obj).openSubgroup)))

private local instance : CompleteSpace P.val := (S.closed P).completeSpace_coe

local notation "prA" => automorphicLevelProjection D C χ J hJ ν μH hν S P hχ (hsm P)
local notation "prF" => cmHarrisSmoothLevelFiniteProjection D C χ J hJ μH ν hν S P hχ (hsm P)

omit [IsCMField F] in
theorem cmHarrisAutomorphicToSmoothLevelFinite_projection (φ : AutoLevel) :
    (M).val (prA φ) = prF ((M).val φ) := by
  apply cmHarrisSmoothLevelFiniteL2_injective D C χ J hJ ν
  rw [cmHarrisAutomorphicToSmoothLevelFinite_L2,
    kottwitzAutomorphicL2_projection D C χ J hJ ν μH hν S P hχ (hsm P),
    cmHarrisSmoothLevelFiniteL2_projection, cmHarrisAutomorphicToSmoothLevelFinite_L2]

local notation "NA" => cmHarrisAutomorphicSpectralSummand D C U χ μH ν hν S hχ hsm P
local notation "NF" => cmHarrisSmoothLevelSpectralSummand D C χ J hJ μH ν hν S P hχ (hsm P)

private local instance : AddCommGroup NA := @Submodule.addCommGroup ℂ AutoLevel _ _ _ NA
private local instance : Module ℂ NA := @Submodule.module ℂ AutoLevel _ _ _ NA
private local instance : AddCommGroup NF := @Submodule.addCommGroup ℂ Ffin _ _ _ NF
private local instance : Module ℂ NF := @Submodule.module ℂ Ffin _ _ _ NF

local notation "κNA" => cmHarrisAutomorphicSpectralSummandCompact D C U χ μH ν hν S hχ hsm P
local notation "δNA" => cmHarrisAutomorphicSpectralSummandLie D C U χ μH ν hν S hχ hsm P
local notation "κNF" => cmHarrisSmoothLevelSpectralSummandCompact D C χ J hJ μH ν hν S P hχ (hsm P)
local notation "δNF" => cmHarrisSmoothLevelSpectralSummandLie D C χ J hJ μH ν hν S P hχ (hsm P)

/-- The automorphic-to-smooth inclusion restricted to an individual spectral summand. -/
def cmHarrisAutomorphicToSmoothSpectralSummand : coefficientIntertwiners κNA δNA κNF δNF := by
  let T : NA →ₗ[ℂ] Ffin := (M).val.comp (NA).subtype
  have hT (a : NA) : T a ∈ NF := by
    have ha : a.val ∈ (prA).range := a.prop
    obtain ⟨b, hb⟩ := ha
    change (M).val a.val ∈ (prF).range
    exact ⟨(M).val b,
      (cmHarrisAutomorphicToSmoothLevelFinite_projection D C U χ μH ν hν S P hχ hsm b).symm.trans
        (congrArg (M).val hb)⟩
  refine ⟨T.codRestrict NF hT, mem_coefficientIntertwiners.mpr ⟨?_, ?_⟩⟩
  · intro k a
    exact Subtype.ext ((mem_coefficientIntertwiners.mp (M).prop).1 k a.val)
  · intro X a
    exact Subtype.ext ((mem_coefficientIntertwiners.mp (M).prop).2 X a.val)

section SummandCohomology

variable {B : Type*} [AddCommGroup B] [Module ℂ B]
  (κB : Representation ℂ (D.archimedeanCentralizer C) B)
  (δB : D.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ B)
  (i : ℕ)

local notation "MP" => cmHarrisAutomorphicToSmoothSpectralSummand D C U χ μH ν hν S P hχ hsm
local notation "iF" => cmHarrisSmoothLevelSpectralInclusion D C χ J hJ μH ν hν S P hχ (hsm P)
local notation "pF" => cmHarrisSmoothLevelSpectralRetraction D C χ J hJ μH ν hν S P hχ (hsm P)
local notation "Hmap[" T "]" => (Pair).cohomologyMap (tensorRightCoefficientIntertwiners κB δB T) i

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 320000 in
/-- The inclusion of automorphic coefficients induces an isomorphism on the cohomology
of each spectral summand whenever it induces an isomorphism on the whole level. -/
theorem cmHarrisAutomorphicToSmoothSpectralSummandCohomology_bijective
    (hD : D.IsDivision) (hM : Function.Bijective Hmap[M]) :
    Function.Bijective Hmap[MP] := by
  let dA := cmHarrisAutomorphicSpectralDecomposition D C U χ μH ν hν S hχ hsm hD
  refine cohomologyMap_tensorRight_bijective_of_retractions (Pair) κB δB i M MP
    (dA.inclusion P) (dA.projection P) iF pF (dA.projection_inclusion P) ?_ ?_ ?_ hM
  · exact LinearMap.ext
      (cmHarrisSmoothLevelSpectralRetraction_inclusion D C χ J hJ μH ν hν S P hχ (hsm P))
  · exact Subtype.ext rfl
  · apply Subtype.ext
    apply LinearMap.ext
    intro a
    exact Subtype.ext
      (cmHarrisAutomorphicToSmoothLevelFinite_projection D C U χ μH ν hν S P hχ hsm a).symm

end SummandCohomology

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
