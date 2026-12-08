import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzFullRealConstituent
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzSpectralExpansion
import Langlands.Representation.Archimedean.HarishChandraCentralCharacter
import Langlands.Shimura.PEL.HarrisCentralAdjoint

/-! # The trace comparison on a specified real constituent -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

open NumberField MeasureTheory Langlands.GroupScheme
open Langlands.Analysis.OperatorIdeals
open Langlands.QuotientIntegration Langlands.TraceFormula Langlands.TraceFormula.L2Factorization
open Langlands.TraceFormula.IsotypicTrace

namespace Langlands.Shimura.KottwitzGlobal

open KottwitzReal LevelHecke

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [_root_.Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G₁" => normOne D.rationalInvolution
local notation "Gf" => AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution
local notation "Gℝ" => AlgebraInvolution.Points D.rationalInvolution ℝ
local notation "H" => QuotientPoints D.rationalInvolution
local notation "Λ" => rationalSubgroup D.rationalInvolution

attribute [local instance high] Langlands.BaseChange.leftQuotientMeasurableSpace
attribute [local instance] Langlands.BaseChange.leftQuotient_borelSpace

private local instance : MeasurableSpace Gf := borel Gf
private local instance : BorelSpace Gf := ⟨rfl⟩

variable (μH : Measure (QuotientPoints D.rationalInvolution))
  (ν : Measure (LeftQuotient (rationalSubgroup D.rationalInvolution)))
  (hν : IsCompatible (rationalSubgroup D.rationalInvolution) μH Measure.count ν)
  [T2Space (QuotientPoints D.rationalInvolution)]
  [LocallyCompactSpace (QuotientPoints D.rationalInvolution)]
  [SecondCountableTopology (QuotientPoints D.rationalInvolution)]
  [DiscreteTopology (rationalSubgroup D.rationalInvolution)]
  [μH.IsHaarMeasure] [μH.IsMulRightInvariant]
  [CompactSpace (LeftQuotient (rationalSubgroup D.rationalInvolution))]
  [SecondCountableTopology (AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution)]
  [LocallyCompactSpace (AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution)]
  (J : OpenSubgroup (AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution))

local notation "V" => Lp ℂ 2 ν
local notation "α" => quotientRealAction D.rationalInvolution μH ν hν
local notation "π" => quotientRightRegular Λ ν hν.right_invariant

variable {χ : Subgroup.center (AlgebraInvolution.Points D.rationalInvolution ℝ) →* ℂˣ}
  (fInf : TestFunction D.rationalInvolution χ) {R : Type*} [CommRing R] (emb : R →+* ℂ)
  (hJ : IsCompact (J : Set (AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution)))
  (w : LevelHeckeAlgebra R J.toSubgroup)
  (S : QuotientSpectrum D.rationalInvolution μH ν hν) (P : S.summands)
  (W : Submodule ℂ (Lp ℂ 2 ν)) [CompleteSpace W]
  (hW : ∀ (a : normOne D.rationalInvolution), ∀ x ∈ W,
    quotientRealAction D.rationalInvolution μH ν hν a x ∈ W)
  (hWirr : ∀ U : Submodule ℂ (Lp ℂ 2 ν), U ≤ W → IsClosed (U : Set (Lp ℂ 2 ν)) →
    (∀ (a : normOne D.rationalInvolution), ∀ x ∈ U,
      quotientRealAction D.rationalInvolution μH ν hν a x ∈ U) → U = ⊥ ∨ U = W)
  (w₀ : W) (hw₀ : ‖w₀‖ = 1) (Y : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν)
  (t : RealRepresentation.{0, 0, 0, 0} D C → ℂ)

local notation "cP" => summandGeometricTerm D μH ν hν J fInf emb hJ w S P
local notation "hCentral" => HasNormOneCentralCharacter D μH ν hν W χ⁻¹

/-- Trace factorization using a specified irreducible real level-fixed
subspace of the adelic summand. -/
def FullConstituentTraceComparison (Q : RealRepresentation.{0, 0, 0, 0} D C) : Prop :=
  (¬ hCentral → cP = 0) ∧
    (hCentral → HasCentralCharacter σ Q.linearAction χ⁻¹ ∧
      cP = t Q * multiplicityTrace S P W hW hWirr w₀ hw₀ Y)

set_option maxHeartbeats 1300000 in
/-- The central character of the chosen real subspace determines which
trace comparison applies, even when the prescribed real trace is zero. -/
theorem fullConstituentTraceComparison (hG : IsConnectedReductive D.rationalGroupScheme)
    (hχi : Continuous (χ⁻¹ : Subgroup.center Gℝ →* ℂˣ)) (hcov : IsCentrallyCovariant D fInf)
    (μ₁ : Measure G₁) [μ₁.IsHaarMeasure] (μf : Measure Gf) [μf.IsHaarMeasure]
    (hμ : Measure.map (orbitProductCoordinates σ) (μ₁.prod μf) = μH)
    (htrace : ∀ Q : RealRepresentation.{0, 0, 0, 0} D C,
      HasCentralCharacter σ Q.linearAction χ⁻¹ → Q.HasTrace μ₁ fInf.toFun (t Q))
    (hY : ∀ x, Y x =
      ∫ g, compactFiniteTest σ χ J.toSubgroup emb J.isOpen hJ w.1 g • π ((1, g) : H) x ∂μf)
    (hWP : W ≤ P.val ⊓ quotientLevelFixed σ μH ν hν J.toSubgroup) (hW₀ : W ≠ ⊥)
    (s : ℂ) (hs : HasDerivAt (fun t => (χ⁻¹ (scalarCentral σ (positiveRealScalarExp t).val) : ℂ)) s 0) :
    let Q := fullRealRepresentationAtLevel D C χ⁻¹ s μH ν hν J hJ W
      (hWP.trans inf_le_right) hW₀ hW hWirr hχi hs
    FullConstituentTraceComparison D C μH ν hν J fInf emb hJ w S P W hW hWirr w₀ hw₀ Y t Q := by
  intro Q
  let F := compactQuotientTest σ χ J.toSubgroup emb J.isOpen hJ fInf w.1
  let B := quotientIntegratedAction σ μH ν hν F
  have hBtc : IsTraceClass B := D.isTraceClass_compactQuotientTest μH ν hν hG fInf emb J hJ w.1
  obtain ⟨X, hX⟩ := exists_realIntegratedOperator D μH ν hν fInf μ₁
  have hFactor (T : W →L[ℂ] W) (htc : IsTraceClass T)
      (hT : ∀ x : W, T x = ∫ a : G₁, fInf.toFun a.val • restrictAction α W hW a x ∂μ₁) :
      cP = operatorTrace T * multiplicityTrace S P W hW hWirr w₀ hw₀ Y :=
    traceCompression_eq_mul emb J hJ fInf w.1 μ₁ μf hμ hBtc S P W hW hWirr
      (hWP.trans inf_le_left) w₀ hw₀ X hX Y hY T hT htc
  constructor
  · intro hn
    have h := hFactor 0 isTraceClass_zero (fun x =>
      (integral_eq_zero_of_not_hasNormOneCentralCharacter D μH ν hν W hW₀ hW hWirr fInf
        hcov hn μ₁ x).symm)
    simpa only [operatorTrace_zero, zero_mul] using h
  · intro hw
    let r := restrictAction α W hW
    have hQ : HasCentralCharacter σ Q.linearAction χ⁻¹ :=
      (hasCentralCharacter_extendNormOneAction_iff σ χ⁻¹ r).mpr
        (fun z hz x => Subtype.ext (hw z hz x x.prop))
    obtain ⟨T, htc, htr, hTint⟩ := htrace Q hQ
    have hT (x : W) : T x = ∫ a : G₁, fInf.toFun a.val • r a x ∂μ₁ := by
      refine (hTint x).2.trans (integral_congr_ae (Filter.Eventually.of_forall fun a => ?_))
      change fInf.toFun a.val • extendNormOneAction σ χ⁻¹ r a.val x = fInf.toFun a.val • r a x
      rw [extendNormOneAction_apply_normOne]
    exact ⟨hQ, (hFactor T htc hT).trans
      (congrArg (· * multiplicityTrace S P W hW hWirr w₀ hw₀ Y) htr)⟩

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
  {B : Type} [AddCommGroup B] [Module K B]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation B)

omit [IsScalarTower ℚ F A] [μH.IsMulRightInvariant] in
/-- In the central-character mismatch case, the same real constituent has
zero relative cohomology in every degree. -/
theorem relativeCohomology_fullRealRepresentationAtLevel_subsingleton
    (hWJ : W ≤ quotientLevelFixed σ μH ν hν J.toSubgroup) (hW₀ : W ≠ ⊥)
    (hχi : Continuous (χ⁻¹ : Subgroup.center Gℝ →* ℂˣ))
    (s : ℂ) (hs : HasDerivAt (fun t => (χ⁻¹ (scalarCentral σ (positiveRealScalarExp t).val) : ℂ)) s 0)
    (hCoeff : HasCentralCharacter σ (D.coefficientRepresentation ρ) χ)
    (hn : ¬ hCentral) (i : ℕ) :
    let Q := fullRealRepresentationAtLevel D C χ⁻¹ s μH ν hν J hJ W hWJ hW₀ hW hWirr hχi hs
    Subsingleton (relativeCohomology D C ρ Q i) := by
  intro Q
  unfold HasNormOneCentralCharacter at hn
  push Not at hn
  obtain ⟨z, hz, x, hx, hne⟩ := hn
  obtain ⟨c, hc⟩ := exists_smul_of_commute α (inner_quotientRealAction σ μH ν hν) W hW hWirr
    hW₀ ⟨z.val, hz⟩ (fun a => Subtype.ext (Subgroup.mem_center_iff.mp z.prop a.val).symm)
  let k := centerToArchimedeanCentralizer D C z
  have hK (v : Q.finitePart.toSubmodule) : Q.compactAction k v = c • v := by
    apply Subtype.ext
    change extendNormOneAction σ χ⁻¹ (restrictAction α W hW) z.val v.val = c • v.val
    rw [extendNormOneAction_apply_normOne σ χ⁻¹ _ ⟨z.val, hz⟩]
    exact Subtype.ext (hc _ v.val.prop)
  have hcd : c * (χ z : ℂ) ≠ 1 := by
    intro he
    have he' : (χ z : ℂ) * c = 1 := (mul_comm _ _).trans he
    apply hne
    rw [hc x hx, MonoidHom.inv_apply, Units.val_inv_eq_inv_val, ← eq_inv_of_mul_eq_one_right he']
  exact (D.archimedeanPair C).subsingleton_tensorCohomology_of_central_mismatch
    (archimedeanPair_ad_of_mem_center D C k z.prop) hK (hCoeff z) hcd i

end Langlands.Shimura.KottwitzGlobal
