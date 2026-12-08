import Langlands.Representation.Archimedean.RelativeCohomologyFiniteVectors
import Langlands.Shimura.PEL.HarrisTaylorCMComponentSmoothRestriction
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzAutomorphicProjection

/-! # The compact-finite part of the smooth Harris level -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open NumberField MeasureTheory
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.QuotientIntegration Langlands.TraceFormula
open scoped Classical TensorProduct

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open KottwitzGlobal KottwitzReal

attribute [local instance 100] LieRing.ofAssociativeRing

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
  (χ : Subgroup.center (AlgebraInvolution.Points D.rationalInvolution ℝ) →* ℂˣ)
  (J : OpenSubgroup (AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution))

local notation "χ₊" => D.kottwitzPositiveScalarCharacter χ
local notation "Form" => D.rationalCharacterFunctions C (D.positiveRealScalarStabilizer C) χ₊
local notation "Level" => CMHarrisSmoothLevel D C χ₊ J.toSubgroup
local notation "κ" => cmHarrisSmoothLevelKAction D C χ₊ J.toSubgroup
local notation "δ" => cmHarrisSmoothLevelLieAction D C χ₊ J.toSubgroup
local notation "evalSmooth" => smoothFunctionOfLevel D C χ J

private local instance : AddCommGroup Level := @Submodule.addCommGroup ℂ Form _ _ _ (Level)
private local instance : Module ℂ Level := @Submodule.module ℂ Form _ _ _ (Level)

/-- The compact-finite vectors of the smooth fixed-character space at finite level. -/
def cmHarrisSmoothLevelFinite : Subrepresentation κ := FiniteVectors.subrepresentation κ

local notation "Ffin" => (cmHarrisSmoothLevelFinite D C χ J).toSubmodule

private local instance : AddCommGroup Ffin := @Submodule.addCommGroup ℂ Level _ _ _ Ffin
private local instance : Module ℂ Ffin := @Submodule.module ℂ Level _ _ _ Ffin

local notation "κfin" => (cmHarrisSmoothLevelFinite D C χ J).toRepresentation

omit [IsCMField F] [Module.Finite ℚ A] in
private theorem mem_finite_lie (X : D.complexLieAlgebra) (φ : Level)
    (hφ : φ ∈ Ffin) : δ X φ ∈ Ffin := by
  let T : Representation.IntertwiningMap κ (D.archimedeanTranslation C) :=
    ⟨evalSmooth, fun k => LinearMap.ext fun v => rfl⟩
  have hT : Function.Injective T := fun _ _ h => Subtype.ext (Subtype.ext (D.rationalToSmooth_injective h))
  have hF : FiniteVectors.IsFiniteVector κ φ := hφ
  have hK : FiniteVectors.IsFiniteVector (D.archimedeanTranslation C) (T φ) := hF.map T
  have hX : D.smoothLie C X (T φ) ∈ D.archimedeanFiniteVectors C :=
    D.smoothLie_mem_archimedeanFiniteVectors C X hK
  exact (FiniteVectors.isFiniteVector_map_iff T hT (δ X φ)).mp hX

/-- The differential restricted to the compact-finite vectors of the smooth level. -/
def cmHarrisSmoothLevelFiniteLie :
    D.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ Ffin :=
  restrictLieAction δ Ffin (mem_finite_lie D C χ J)

local notation "δfin" => cmHarrisSmoothLevelFiniteLie D C χ J
local notation "Pair" => D.archimedeanPair C

/-- Inclusion of the compact-finite vectors into the smooth level space. -/
def cmHarrisSmoothLevelFiniteInclusion : coefficientIntertwiners κfin δfin κ δ :=
  ⟨(Ffin).subtype, mem_coefficientIntertwiners.mpr ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩

variable {B : Type*} [AddCommGroup B] [Module ℂ B] [Module.Finite ℂ B]
  (κB : Representation ℂ (D.archimedeanCentralizer C) B)
  (δB : D.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ B)

/-- With finite-dimensional additional coefficients, the compact-finite inclusion
induces an isomorphism on relative cohomology. -/
def cmHarrisSmoothLevelFiniteCohomologyEquiv (i : ℕ) :
    (Pair).tensorCohomology κfin δfin κB δB i ≃ₗ[ℂ] (Pair).tensorCohomology κ δ κB δB i := by
  let : Module.Finite ℂ D.complexLieAlgebra := D.finite_complexLieAlgebra
  exact (Pair).cohomologyTensorEquivOfFiniteVectors κB δB
    (cmHarrisSmoothLevelFiniteInclusion D C χ J) (Submodule.subtype_injective _)
    (fun v hv => ⟨⟨v, hv⟩, rfl⟩) i

section Projection

local notation "σ" => D.rationalInvolution
local notation "Gf" => AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution
local notation "H" => QuotientPoints D.rationalInvolution
local notation "Λ" => rationalSubgroup D.rationalInvolution

attribute [local instance high] Langlands.BaseChange.leftQuotientMeasurableSpace
attribute [local instance] Langlands.BaseChange.leftQuotient_borelSpace

private local instance : MeasurableSpace Gf := borel Gf
private local instance : BorelSpace Gf := ⟨rfl⟩

variable (hJ : IsCompact (J : Set (AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution)))
  (μH : Measure (QuotientPoints D.rationalInvolution))
  (ν : Measure (LeftQuotient (rationalSubgroup D.rationalInvolution)))
  (hν : IsCompatible (rationalSubgroup D.rationalInvolution) μH Measure.count ν)
  [T2Space (QuotientPoints D.rationalInvolution)]
  [DiscreteTopology (rationalSubgroup D.rationalInvolution)]
  [CompactSpace (LeftQuotient (rationalSubgroup D.rationalInvolution))]
  [SecondCountableTopology (AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution)]
  [LocallyCompactSpace (AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution)]
  [IsFiniteMeasure ν] [ν.IsOpenPosMeasure]
  (S : QuotientSpectrum D.rationalInvolution μH ν hν) (P : S.summands)

local notation "V" => Lp ℂ 2 ν
local notation "j" => smoothLevelL2 D C χ J hJ ν
local notation "Kact" => D.kottwitzQuotientCompactRepresentation C χ ν hν.right_invariant

/-- The quotient Hilbert embedding restricted to compact-finite smooth level vectors. -/
def cmHarrisSmoothLevelFiniteL2 : Ffin →ₗ[ℂ] V := (j).comp (Ffin).subtype

local notation "jfin" => cmHarrisSmoothLevelFiniteL2 D C χ J hJ ν

omit [IsCMField F] [T2Space H] [DiscreteTopology Λ] [SecondCountableTopology Gf]
  [LocallyCompactSpace Gf] in
theorem cmHarrisSmoothLevelFiniteL2_injective : Function.Injective jfin :=
  (smoothLevelL2_injective D C χ J hJ ν).comp Subtype.val_injective

private local instance : CompleteSpace P.val := (S.closed P).completeSpace_coe

local notation "prP" => P.val.starProjection

variable (hχ : Continuous χ)
  (hsm : HasMultiplierOneSmoothImages D C
    (multiplierOneMatrixAction D C (quotientLevelSummandRealAction D.rationalInvolution μH ν hν S P J)))

/-- The orthogonal projection lifted to the compact-finite smooth level. -/
def cmHarrisSmoothLevelFiniteProjection : Ffin →ₗ[ℂ] Ffin := by
  let e := LinearEquiv.ofInjective jfin (cmHarrisSmoothLevelFiniteL2_injective D C χ J hJ ν)
  let T : Ffin →ₗ[ℂ] V := (prP).toLinearMap.comp jfin
  have hT (φ : Ffin) : T φ ∈ LinearMap.range jfin := by
    let b := smoothLevelL2CompactIntertwiner D C χ J hJ ν hν.right_invariant
    let r : (Kact).IntertwiningMap Kact :=
      ⟨(prP).toLinearMap, fun k => LinearMap.ext
        (quotientSummand_starProjection_compact D C χ μH ν hν S P k)⟩
    have hφ : FiniteVectors.IsFiniteVector κ φ.val := φ.prop
    have hb : FiniteVectors.IsFiniteVector Kact (j φ.val) := hφ.map b
    obtain ⟨ψ, hψ⟩ := exists_smoothLevel_projection D C χ μH ν hν S P J hJ hχ hsm φ.val hb
    have hk : FiniteVectors.IsFiniteVector Kact (b ψ) := by
      change FiniteVectors.IsFiniteVector Kact (j ψ)
      rw [hψ]
      exact hb.map r
    have hinj : Function.Injective b := smoothLevelL2_injective D C χ J hJ ν
    exact ⟨⟨ψ, (FiniteVectors.isFiniteVector_map_iff b hinj ψ).mp hk⟩, hψ⟩
  exact e.symm.toLinearMap.comp (T.codRestrict _ hT)

local notation "liftP" => cmHarrisSmoothLevelFiniteProjection D C χ J hJ μH ν hν S P hχ hsm

omit [IsCMField F] in
theorem cmHarrisSmoothLevelFiniteL2_projection (φ : Ffin) :
    jfin (liftP φ) = prP (jfin φ) := by
  unfold cmHarrisSmoothLevelFiniteProjection
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  exact congrArg (fun w : LinearMap.range jfin => w.val)
    ((LinearEquiv.ofInjective jfin (cmHarrisSmoothLevelFiniteL2_injective D C χ J hJ ν)).apply_symm_apply _)

theorem cmHarrisSmoothLevelFiniteProjection_compact (k : D.archimedeanCentralizer C) (φ : Ffin) :
    liftP (κfin k φ) = κfin k (liftP φ) := by
  apply cmHarrisSmoothLevelFiniteL2_injective D C χ J hJ ν
  rw [cmHarrisSmoothLevelFiniteL2_projection]
  change prP (j (κ k φ.val)) = j (κ k (liftP φ).val)
  rw [smoothLevelL2_compact D C χ J hJ ν hν.right_invariant,
    smoothLevelL2_compact D C χ J hJ ν hν.right_invariant]
  change prP (Kact k (jfin φ)) = Kact k (jfin (liftP φ))
  rw [cmHarrisSmoothLevelFiniteL2_projection]
  exact quotientSummand_starProjection_compact D C χ μH ν hν S P k (jfin φ)

theorem cmHarrisSmoothLevelFiniteProjection_lie (X : D.complexLieAlgebra) (φ : Ffin) :
    liftP (δfin X φ) = δfin X (liftP φ) := by
  have hreal (Y : D.realLieAlgebra) :
      liftP (δfin ((1 : ℂ) ⊗ₜ[ℝ] Y) φ) = δfin ((1 : ℂ) ⊗ₜ[ℝ] Y) (liftP φ) := by
    apply cmHarrisSmoothLevelFiniteL2_injective D C χ J hJ ν
    rw [cmHarrisSmoothLevelFiniteL2_projection]
    exact (smoothLevelL2_projection_lie D C χ μH ν hν S P J hJ hχ φ.val (liftP φ).val
      (cmHarrisSmoothLevelFiniteL2_projection D C χ J hJ μH ν hν S P hχ hsm φ) Y).symm
  induction X using TensorProduct.inductionOn with
  | tmul c Y =>
    have hc : c ⊗ₜ[ℝ] Y = c • ((1 : ℂ) ⊗ₜ[ℝ] Y) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    simp only [hc, map_smul, LinearMap.smul_apply, hreal]
  | add X Y hX hY =>
    simp only [map_add, LinearMap.add_apply, hX, hY]

/-- The projected compact-finite smooth coefficients intertwine both relative actions. -/
def cmHarrisSmoothLevelFiniteProjectionIntertwiner :
    coefficientIntertwiners κfin δfin κfin δfin :=
  ⟨liftP, mem_coefficientIntertwiners.mpr
    ⟨cmHarrisSmoothLevelFiniteProjection_compact D C χ J hJ μH ν hν S P hχ hsm,
      cmHarrisSmoothLevelFiniteProjection_lie D C χ J hJ μH ν hν S P hχ hsm⟩⟩

/-- The image of a spectral projection on the compact-finite smooth level. -/
def cmHarrisSmoothLevelSpectralSummand : Submodule ℂ Ffin := (liftP).range

local notation "N" => cmHarrisSmoothLevelSpectralSummand D C χ J hJ μH ν hν S P hχ hsm

private local instance : AddCommGroup N := @Submodule.addCommGroup ℂ Ffin _ _ _ N
private local instance : Module ℂ N := @Submodule.module ℂ Ffin _ _ _ N

/-- Compact translation on a smooth spectral summand. -/
def cmHarrisSmoothLevelSpectralSummandCompact :
    Representation ℂ (D.archimedeanCentralizer C) N := by
  let R : Subrepresentation κfin := ⟨N, fun k b hb => by
    change b ∈ (liftP).range at hb
    obtain ⟨a, ha⟩ := hb
    change κfin k b ∈ (liftP).range
    exact ⟨κfin k a, (cmHarrisSmoothLevelFiniteProjection_compact D C χ J hJ μH ν hν S P hχ hsm k a).trans
      (congrArg (κfin k) ha)⟩⟩
  exact R.toRepresentation

/-- Right differentiation on a smooth spectral summand. -/
def cmHarrisSmoothLevelSpectralSummandLie : D.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ N :=
  restrictLieAction δfin N fun X b hb => by
    change b ∈ (liftP).range at hb
    obtain ⟨a, ha⟩ := hb
    change δfin X b ∈ (liftP).range
    exact ⟨δfin X a, (cmHarrisSmoothLevelFiniteProjection_lie D C χ J hJ μH ν hν S P hχ hsm X a).trans
      (congrArg (δfin X) ha)⟩

local notation "κN" => cmHarrisSmoothLevelSpectralSummandCompact D C χ J hJ μH ν hν S P hχ hsm
local notation "δN" => cmHarrisSmoothLevelSpectralSummandLie D C χ J hJ μH ν hν S P hχ hsm

/-- The inclusion of the smooth spectral summand into the compact-finite level space. -/
def cmHarrisSmoothLevelSpectralInclusion : coefficientIntertwiners κN δN κfin δfin :=
  ⟨(N).subtype, mem_coefficientIntertwiners.mpr ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩

/-- Projection from the compact-finite smooth level space into a spectral summand. -/
def cmHarrisSmoothLevelSpectralRetraction : coefficientIntertwiners κfin δfin κN δN :=
  ⟨(liftP).rangeRestrict, mem_coefficientIntertwiners.mpr
    ⟨fun k x => Subtype.ext (cmHarrisSmoothLevelFiniteProjection_compact D C χ J hJ μH ν hν S P hχ hsm k x),
      fun X x => Subtype.ext (cmHarrisSmoothLevelFiniteProjection_lie D C χ J hJ μH ν hν S P hχ hsm X x)⟩⟩

theorem cmHarrisSmoothLevelFiniteProjection_idempotent (φ : Ffin) :
    liftP (liftP φ) = liftP φ := by
  apply cmHarrisSmoothLevelFiniteL2_injective D C χ J hJ ν
  rw [cmHarrisSmoothLevelFiniteL2_projection, cmHarrisSmoothLevelFiniteL2_projection]
  exact (Submodule.starProjection_eq_self_iff (K := P.val)).mpr (P.val.starProjection_apply_mem _)

theorem cmHarrisSmoothLevelSpectralRetraction_inclusion (a : N) :
    (cmHarrisSmoothLevelSpectralRetraction D C χ J hJ μH ν hν S P hχ hsm).val
      ((cmHarrisSmoothLevelSpectralInclusion D C χ J hJ μH ν hν S P hχ hsm).val a) = a := by
  apply Subtype.ext
  have ha : a.val ∈ (liftP).range := a.prop
  obtain ⟨b, hb⟩ := ha
  change liftP a.val = a.val
  rw [← hb, cmHarrisSmoothLevelFiniteProjection_idempotent]

end Projection

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
