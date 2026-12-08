import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzAutomorphicFiniteSupport
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzAutomorphicLevelAction

/-! # Finite Hecke operators on the automorphic spectral summands -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

open NumberField MeasureTheory Set
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.QuotientIntegration Langlands.TraceFormula
open scoped Classical

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open CompactOpenLevel KottwitzGlobal KottwitzReal LevelHecke

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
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
local notation "G₁" => normOne D.rationalInvolution
local notation "Λ" => rationalSubgroup D.rationalInvolution
local notation "J" => (inverseOpposite U.obj).openSubgroup
local notation "hJ" => (inverseOpposite U.obj).isCompact
local notation "z" => D.positiveRealScalarStabilizer C
local notation "χ₊" => D.kottwitzPositiveScalarCharacter χ
local notation "Auto" => D.automorphicCharacterForms C z χ₊
local notation "πa" => D.automorphicCharacterFiniteAction C z χ₊
local notation "AutoLevel" => Langlands.fixedVectors (R := ℂ) (V := Auto) πa (J).toSubgroup
local notation "hz" => D.positiveRealScalarStabilizer_commute C
local notation "ha" => D.positiveRealScalarStabilizer_ad C
local notation "κa" => D.automorphicCharacterLevelKAction C z χ₊ hz (J).toSubgroup
local notation "δa" => D.automorphicCharacterLevelLieAction C z χ₊ ha (J).toSubgroup

private local instance : AddCommGroup AutoLevel := @Submodule.addCommGroup ℂ Auto _ _ _ (AutoLevel)
private local instance : Module ℂ AutoLevel := @Submodule.module ℂ Auto _ _ _ (AutoLevel)

variable {R : Type*} [CommRing R] (emb : R →+* ℂ)
  (w : LevelHeckeAlgebra R (inverseOpposite U.obj).subgroup)

local notation "wC" => changeCoefficientRing (J).toSubgroup emb w

set_option backward.isDefEq.respectTransparency true in
/-- The finite Hecke endomorphism of the fixed-character automorphic level. -/
def cmHarrisAutomorphicLevelHecke : coefficientIntertwiners κa δa κa δa := by
  let t : LevelHeckeAlgebra ℂ (J).toSubgroup := wC
  have ht := hecke_mem_coefficientIntertwiners
    (G := Gf) (K := D.archimedeanCentralizer C) (L := D.complexLieAlgebra) (W := Auto)
    (σG := πa) (J).toSubgroup
    (D.automorphicCharacterKAction C z χ₊ hz) (D.automorphicCharacterLieAction C z χ₊ ha)
    (D.automorphicCharacterFiniteAction_commute_k C z χ₊ hz)
    (D.automorphicCharacterFiniteAction_commute_lie C z χ₊ ha) t
  exact ⟨Algebra.lsmul ℂ ℂ AutoLevel t, ht⟩

attribute [local instance high] Langlands.BaseChange.leftQuotientMeasurableSpace
attribute [local instance] Langlands.BaseChange.leftQuotient_borelSpace

private local instance : MeasurableSpace Gf := borel Gf
private local instance : BorelSpace Gf := ⟨rfl⟩

variable (μH : Measure (QuotientPoints D.rationalInvolution))
  (ν : Measure (LeftQuotient (rationalSubgroup D.rationalInvolution)))
  (hν : IsCompatible (rationalSubgroup D.rationalInvolution) μH Measure.count ν)
  [CompactSpace (LeftQuotient (rationalSubgroup D.rationalInvolution))]
  [IsFiniteMeasure ν] [ν.IsOpenPosMeasure]

local notation "V" => Lp ℂ 2 ν
local notation "jA" => D.kottwitzAutomorphicL2 C χ ν
local notation "π" => quotientRightRegular Λ ν hν.right_invariant
local notation "πQ" => quotientFiniteRepresentation σ μH ν hν χ
local notation "Yfin" => finiteScaleTwistedHeckeSum σ
  ((π).comp (MonoidHom.inr G₁ Gf)) χ emb w.val

omit [ν.IsOpenPosMeasure] in
/-- The Hilbert realization of the finite Hecke action is the normalized coset sum. -/
theorem cmHarrisAutomorphicLevelHecke_L2 (a : AutoLevel) :
    jA ((cmHarrisAutomorphicLevelHecke D C U χ emb w).val a).val = Yfin (jA a.val) := by
  let j := D.kottwitzAutomorphicL2Intertwiner C χ μH ν hν
  let v : Langlands.fixedVectors (R := ℂ) πQ (J).toSubgroup :=
    fixedVectorsMap j (J).toSubgroup a
  have h := D.kottwitzAutomorphicL2Intertwiner_heckeAct C χ μH ν hν emb w a
  exact (congrArg (fun y : Langlands.fixedVectors (R := ℂ) πQ (J).toSubgroup => y.val) h).trans
    (quotientFiniteRepresentation_heckeAct σ μH ν hν χ emb w v)

variable [T2Space (QuotientPoints D.rationalInvolution)]
  [DiscreteTopology (rationalSubgroup D.rationalInvolution)]
  [SecondCountableTopology (AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution)]
  [LocallyCompactSpace (AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution)]
  [IsCMField F]
  (S : QuotientSpectrum D.rationalInvolution μH ν hν) (P : S.summands) (hχ : Continuous χ)
  (hsm : ∀ P : S.summands, HasMultiplierOneSmoothImages D C
    (multiplierOneMatrixAction D C
      (quotientLevelSummandRealAction D.rationalInvolution μH ν hν S P (inverseOpposite U.obj).openSubgroup)))

private local instance : CompleteSpace P.val := (S.closed P).completeSpace_coe

local notation "prP" => P.val.starProjection
local notation "prA" => automorphicLevelProjection D C χ J hJ ν μH hν S P hχ (hsm P)
local notation "TA" => cmHarrisAutomorphicLevelHecke D C U χ emb w

omit [IsCMField F] [IsScalarTower E F A] [CompactSpace (LeftQuotient Λ)]
  [IsFiniteMeasure ν] [ν.IsOpenPosMeasure] [T2Space (QuotientPoints σ)] [DiscreteTopology Λ]
  [SecondCountableTopology Gf] [LocallyCompactSpace Gf] in
private theorem starProjection_finiteScaleTwistedHeckeSum (v : V) :
    prP (Yfin v) = Yfin (prP v) := by
  simp only [finiteScaleTwistedHeckeSum_apply, Finsupp.sum, map_sum, map_smul, MonoidHom.comp_apply,
    quotientSummand_starProjection_rightRegular D μH ν hν S P]

omit [IsCMField F] in
theorem cmHarrisAutomorphicLevelHecke_projection (a : AutoLevel) :
    prA ((TA).val a) = (TA).val (prA a) := by
  apply Subtype.ext
  apply D.kottwitzAutomorphicL2_injective C χ ν
  have hP (v : AutoLevel) : jA (prA v).val = prP (jA v.val) :=
    kottwitzAutomorphicL2_projection D C χ J hJ ν μH hν S P hχ (hsm P) v
  have hT (v : AutoLevel) : jA ((TA).val v).val = Yfin (jA v.val) :=
    cmHarrisAutomorphicLevelHecke_L2 D C U χ emb w μH ν hν v
  calc
    jA (prA ((TA).val a)).val = prP (jA ((TA).val a).val) := hP ((TA).val a)
    _ = prP (Yfin (jA a.val)) := congrArg (fun v : V => prP v) (hT a)
    _ = Yfin (prP (jA a.val)) := starProjection_finiteScaleTwistedHeckeSum D U χ emb w μH ν hν S P _
    _ = Yfin (jA (prA a).val) := congrArg (fun v : V => Yfin v) (hP a).symm
    _ = jA ((TA).val (prA a)).val := (hT (prA a)).symm

local notation "N" => cmHarrisAutomorphicSpectralSummand D C U χ μH ν hν S hχ hsm P
local notation "κN" => cmHarrisAutomorphicSpectralSummandCompact D C U χ μH ν hν S hχ hsm P
local notation "δN" => cmHarrisAutomorphicSpectralSummandLie D C U χ μH ν hν S hχ hsm P

private local instance : AddCommGroup N := @Submodule.addCommGroup ℂ AutoLevel _ _ _ N
private local instance : Module ℂ N := @Submodule.module ℂ AutoLevel _ _ _ N

/-- Finite Hecke operators restrict to the automorphic spectral summands. -/
def cmHarrisAutomorphicSpectralSummandHecke : coefficientIntertwiners κN δN κN δN := by
  let TN : N →ₗ[ℂ] AutoLevel := (TA).val.comp (N).subtype
  have hTN (a : N) : TN a ∈ N := by
    obtain ⟨b, hb⟩ := show a.val ∈ (prA).range from a.prop
    exact ⟨(TA).val b, (cmHarrisAutomorphicLevelHecke_projection D C U χ emb w μH ν hν S P hχ hsm b).trans
      (congrArg (TA).val hb)⟩
  exact ⟨TN.codRestrict N hTN, mem_coefficientIntertwiners.mpr
    ⟨fun k x => Subtype.ext ((mem_coefficientIntertwiners.mp (TA).prop).1 k x.val),
      fun X x => Subtype.ext ((mem_coefficientIntertwiners.mp (TA).prop).2 X x.val)⟩⟩

omit [IsCMField F] in
theorem cmHarrisAutomorphicSpectralSummandHecke_L2 (a : N) :
    jA (((cmHarrisAutomorphicSpectralSummandHecke D C U χ emb w μH ν hν S P hχ hsm).val a).val).val =
      Yfin (jA a.val.val) :=
  cmHarrisAutomorphicLevelHecke_L2 D C U χ emb w μH ν hν a.val

section HilbertHecke

local notation "α" => quotientRealAction σ μH ν hν
local notation "Qfixed" => quotientLevelFixed σ μH ν hν (J).toSubgroup
local notation "Pj" => (P.val ⊓ Qfixed : Submodule ℂ V)

variable [LocallyCompactSpace (QuotientPoints D.rationalInvolution)]
  [SecondCountableTopology (QuotientPoints D.rationalInvolution)] [μH.IsHaarMeasure]

omit [IsCMField F] [IsScalarTower E F A] [IsFiniteMeasure ν] [ν.IsOpenPosMeasure] in
theorem finiteScaleTwistedHeckeSum_commute_real (a : G₁) : Commute Yfin (α a) := by
  apply ContinuousLinearMap.ext
  intro v
  change Yfin (α a v) = α a (Yfin v)
  simp only [finiteScaleTwistedHeckeSum_apply, Finsupp.sum, map_sum, map_smul, MonoidHom.comp_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  exact congrArg (fun x : V => ((finiteScaleCharacter σ χ q.out : ℂ) * emb (w.val q)) • x)
    (quotientRightRegular_real_finite_comm σ μH ν hν a q.out v)

omit [IsCMField F] [IsScalarTower E F A] [CompactSpace (LeftQuotient Λ)]
  [IsFiniteMeasure ν] [ν.IsOpenPosMeasure] [T2Space (QuotientPoints σ)] [DiscreteTopology Λ]
  [SecondCountableTopology Gf] [LocallyCompactSpace Gf] [LocallyCompactSpace (QuotientPoints σ)]
  [SecondCountableTopology (QuotientPoints σ)] [μH.IsHaarMeasure] in
theorem finiteScaleTwistedHeckeSum_mem_levelSummand {v : V} (hv : v ∈ Pj) :
    Yfin v ∈ Pj := by
  have hfixed : Langlands.fixedVectors (R := ℂ) πQ (J).toSubgroup = Qfixed :=
    fixedVectors_quotientFiniteRepresentation σ μH ν hν χ (J).toSubgroup hJ
  let x : Langlands.fixedVectors (R := ℂ) πQ (J).toSubgroup := ⟨v, hfixed.symm ▸ hv.2⟩
  let y := heckeAct πQ (J).toSubgroup (J).toSubgroup wC x
  have hy : (y : V) = Yfin v := quotientFiniteRepresentation_heckeAct σ μH ν hν χ emb w x
  refine ⟨?_, hy ▸ (hfixed ▸ y.prop)⟩
  rw [finiteScaleTwistedHeckeSum_apply, Finsupp.sum]
  exact P.val.sum_mem fun q _ => P.val.smul_mem _
    (S.invariant P ((1, q.out) : QuotientPoints σ) v hv.1)

variable (μf : Measure (AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution)) [μf.IsHaarMeasure]

omit [IsCMField F] [IsScalarTower E F A] [CompactSpace (LeftQuotient Λ)]
  [IsFiniteMeasure ν] [ν.IsOpenPosMeasure] [SecondCountableTopology Gf] [LocallyCompactSpace Gf]
  [SecondCountableTopology (QuotientPoints σ)] [μH.IsHaarMeasure] in
theorem integral_finiteHecke_eq_finiteScaleTwistedHeckeSum
    (hvol : μf ((inverseOpposite U.obj).openSubgroup :
      Set (AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution)) = 1)
    (v : V) (hv : v ∈ Qfixed) :
    (∫ g, compactFiniteTest σ χ (J).toSubgroup emb (J).isOpen hJ w.val g •
      π ((1, g) : QuotientPoints σ) v ∂μf) = Yfin v := by
  let : T2Space (LeftQuotient Λ) := leftQuotient_t2Space Λ Subgroup.isClosed_of_discreteTopology
  let : ν.Regular := hν.regular
  let β := (π).comp (MonoidHom.inr G₁ Gf)
  have hβ (x : V) : Continuous (fun g : Gf => β g x) :=
    (continuous_quotientRightRegular_apply Λ ν hν.right_invariant x).comp
      (continuous_const.prodMk continuous_id)
  exact integral_compactFiniteTest_apply_fixed σ β hβ μf (J).toSubgroup (J).isOpen hJ hvol
    emb w.val v hv

end HilbertHecke

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
