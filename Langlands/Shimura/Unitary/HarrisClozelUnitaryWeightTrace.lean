import Langlands.Shimura.Unitary.HarrisClozelObstructedFibre
import Langlands.Shimura.Unitary.HarrisClozelUnmatchedUnitaryWeights
import Langlands.Shimura.Unitary.HarrisClozelDivisionFibreVanishing

/-! # Comparison of traces using weight matching only for unitary norms -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2400000

open MeasureTheory NumberField
open Langlands.BaseChange Langlands.QuotientIntegration Langlands.TraceFormula
open scoped CompactlySupported TensorProduct

namespace Langlands.Shimura.HarrisClozel

open private instIsMulRightInvariantMapCentralizer' from Langlands.Shimura.Unitary.HarrisClozelGeometricMatchedUnits


open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.JacquetLanglands
open Langlands.GroupScheme Langlands.ClassFieldTheory.Global
open Langlands.Shimura.AlgebraInvolution Langlands.Shimura.ClozelRealPlace
open Langlands.Analysis.OperatorIdeals
open scoped CategoryTheory.MonObj

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]
  [DivisionRing A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [FiniteDimensional F A] [Algebra.IsCentral F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  [Algebra ℚ (Adeles E)]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  (hG₀ : D.rationalUnitaryGroupScheme.IsConnectedReductive)

set_option hygiene false in
local notation "Gd" => divisionGroup (E := F) (A := A)
set_option hygiene false in
local notation "Nd" => normOneSubgroup F Gd
set_option hygiene false in
local notation "Γ" => rationalNormOneSubgroup F Gd
set_option hygiene false in
local notation "s" => D.involution.baseChange (Adeles E)
set_option hygiene false in
local notation "coord" => divisionAdelicTensorUnitsEquiv (E := E) (F := F) (A := A)
set_option hygiene false in
local notation "G₀" => D.rationalUnitaryGroupScheme
set_option hygiene false in
local notation "N₀" => normOneSubgroup ℚ G₀
set_option hygiene false in
local notation "Γ₀" => rationalNormOneSubgroup ℚ G₀
set_option hygiene false in
local notation "AG" => AdelicGroupPoints F Gd
set_option hygiene false in
local notation "H₀" => AdelicGroupPoints ℚ G₀
set_option hygiene false in
local notation "θN" =>
  MulEquiv.toMonoidHom (ContinuousMulEquiv.toMulEquiv (divisionNormOneInvolution D))

private local instance traceInstFieldNormCentralizer (δ : Aˣ)
    [h : Fact (IsRegular F A (D.involution.twistedNorm δ))] :
    Field (D.involution.normCentralizer δ) :=
  regularNormCentralizerField D.toSecondKindInvolution δ h.out
private local instance traceInstFiniteDimensionalNormCentralizer (δ : Aˣ)
    [Fact (IsRegular F A (D.involution.twistedNorm δ))] :
    FiniteDimensional E (D.involution.normCentralizer δ) :=
  regularNormCentralizer_finite D.toSecondKindInvolution δ
private local instance traceInstIsQuadraticExtensionNormCentralizer (δ : Aˣ)
    [Fact (IsRegular F A (D.involution.twistedNorm δ))] :
    Algebra.IsQuadraticExtension (regularNormFixedField D.toSecondKindInvolution δ)
      (D.involution.normCentralizer δ) :=
  regularNorm_isQuadraticExtension D.toSecondKindInvolution δ
private local instance traceInstFiniteDimensionalFixedField (δ : Aˣ)
    [Fact (IsRegular F A (D.involution.twistedNorm δ))] :
    FiniteDimensional (regularNormFixedField D.toSecondKindInvolution δ)
      (D.involution.normCentralizer δ) :=
  .of_finrank_pos (by rw [Algebra.IsQuadraticExtension.finrank_eq_two]; decide)
private local instance traceInstNumberFieldNormCentralizer (δ : Aˣ)
    [Fact (IsRegular F A (D.involution.twistedNorm δ))] :
    NumberField (D.involution.normCentralizer δ) :=
  NumberField.of_module_finite E _
private local instance traceInstNumberFieldFixedField (δ : Aˣ)
    [Fact (IsRegular F A (D.involution.twistedNorm δ))] :
    NumberField (regularNormFixedField D.toSecondKindInvolution δ) :=
  NumberField.of_module_finite E _

attribute [local instance high] Langlands.BaseChange.leftQuotientMeasurableSpace
attribute [local instance] Langlands.BaseChange.leftQuotient_borelSpace

attribute [local instance] instIsMulRightInvariantMapCentralizer'

/-- A twisted norm is represented on at least one of the two geometric sides.
The comparison uses this predicate at unitary norms. -/
def IsRepresentedTwistedNorm (φ : Nd → ℂ) (f : H₀ → ℂ) (δ : Aˣ) : Prop :=
  (∃ z : Γ, (∃ x : Nd, φ (twistedConj θN x (z : Nd)) ≠ 0) ∧
      (s).twistedNorm (coord (z : Nd).val) = (s).twistedNorm (baseChangeUnit (Adeles E) δ)) ∨
    ∃ q : Γ₀, IsUnitaryContributingPoint D hG₀ f q ∧
      (rationalNormOneEquiv D q).val = D.involution.twistedNorm δ

variable (hG : IsConnectedReductive Gd)
  (p : Langlands.Global.FinitePlace F) {Δ : Type} [Ring Δ] [IsSimpleRing Δ]
  [Algebra (FiniteCompletion F p) Δ] [FiniteDimensional (FiniteCompletion F p) Δ]
  [Algebra.IsCentral (FiniteCompletion F p) Δ]
  (tp : FiniteCompletion F p ⊗[F] A ≃ₐ[FiniteCompletion F p] Δ)
  (S : Finset (Place F)) (fLocal : (j : Place F) → PlaceGroupPoints F Gd j → ℂ)
  (U : (j : Place F) → Subgroup (PlaceGroupPoints F Gd j))
  (φ : AG → ℂ) (hφ : IsAdelicTestFunction F Gd φ)
  (hφI : Integrable φ (Measure.haar : Measure AG))
  (hfac : IsAdelicFactorization F S fLocal U φ)
  (hsupp : HasRegularTwistedNormSupport D p tp φ)
  (μreal : Measure (ComplexGroup n)) [μreal.IsHaarMeasure]
  (f : H₀ → ℂ) (hf : IsAdelicTestFunction ℚ G₀ f)
  (hfI : Integrable f (Measure.haar : Measure H₀))
  (μF : ∀ δ : Aˣ, Measure (divisionNormOneFibreCentralizer D δ))
  [∀ δ, (μF δ).IsHaarMeasure] [∀ δ, (μF δ).Regular] [∀ δ, (μF δ).IsMulRightInvariant]
  (νF : ∀ δ : Aˣ, Measure (LeftQuotient (divisionNormOneFibreCentralizer D δ)))
  (hνF : ∀ δ, IsCompatible (divisionNormOneFibreCentralizer D δ) (Measure.haar : Measure Nd)
    (μF δ) (νF δ))
  (νΓF : ∀ δ : Aˣ,
    Measure (LeftQuotient ((Γ).subgroupOf (divisionNormOneFibreCentralizer D δ))))
  (hνΓF : ∀ δ, IsCompatible ((Γ).subgroupOf (divisionNormOneFibreCentralizer D δ)) (μF δ)
    Measure.count (νΓF δ))
  (hadm : ∀ z : Γ, ∃ (mz : Measure (twistedCentralizer θN (z : Nd)))
    (nz : Measure (LeftQuotient (twistedCentralizer θN (z : Nd))))
    (nD : Measure (LeftQuotient ((Γ).subgroupOf (twistedCentralizer θN (z : Nd)))))
    (_ : mz.IsMulRightInvariant) (_ : IsFiniteMeasureOnCompacts mz) (_ : mz.IsOpenPosMeasure),
      IsCompatible (twistedCentralizer θN (z : Nd)) (Measure.haar : Measure Nd) mz nz ∧
      IsCompatible ((Γ).subgroupOf (twistedCentralizer θN (z : Nd))) mz Measure.count nD)

include tp hfac hsupp hf hνF hνΓF hadm

/-- The trace comparison assuming sign invariance of the orbital integrals on
represented regular unitary fibres. -/
theorem divisionTwistedTrace_eq_half_unitaryTrace_of_signInvariantWeights
    (hsign : ∀ (δ : Aˣ) [Fact (IsRegular F A (D.involution.twistedNorm δ))],
      D.involution.twistedNorm δ ∈ D.involution.unitary →
      IsRepresentedTwistedNorm D hG₀ (canonicalNormOneTest F Gd hG ⟨⟨φ, hφ.1.1⟩, hφ.2.1⟩) f δ →
      HasRealSignInvariantFibreIntegrals D δ (νF δ)
        (canonicalNormOneTest F Gd hG ⟨⟨φ, hφ.1.1⟩, hφ.2.1⟩))
    (ho : ∀ (δ : Aˣ) [Fact (IsRegular F A (D.involution.twistedNorm δ))],
      (∀ y : Aˣ, y⁻¹ * D.involution.twistedNorm δ * y ∉ D.involution.unitary) →
      ∀ x : Nd, x ∈ Γ → (s).twistedNorm (coord x.val) =
          (s).twistedNorm (baseChangeUnit (Adeles E) δ) → HasObstructedRealFactor D S fLocal x.val)
    (hreg : ∀ q : Γ₀, IsUnitaryContributingPoint D hG₀ f q →
      IsRegular F A ((rationalNormOneEquiv D q : D.involution.unitary) : Aˣ))
    (hνC : ∀ (δ : Aˣ) [Fact (IsRegular F A (D.involution.twistedNorm δ))] (q : Γ₀)
      (hq : ((rationalNormOneEquiv D q : D.involution.unitary) : Aˣ) =
        D.involution.twistedNorm δ),
      ∃ nq : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id N₀) (q : N₀))),
        IsCompatible (twistedCentralizer (MonoidHom.id N₀) (q : N₀))
          (Measure.haar : Measure N₀)
          (Measure.map (divisionUnitaryCentralizerEquiv D hG₀ δ hG q hq) (μF δ)) nq)
    (hassoc : ∀ (δ : Aˣ) [Fact (IsRegular F A (D.involution.twistedNorm δ))] (q : Γ₀)
      (hq : ((rationalNormOneEquiv D q : D.involution.unitary) : Aˣ) =
        D.involution.twistedNorm δ),
      divisionFibreTotalWeight D δ (νF δ) (canonicalNormOneTest F Gd hG ⟨⟨φ, hφ.1.1⟩, hφ.2.1⟩) =
        unitaryContributingTotalWeight D hG₀ δ hq
          (Measure.map (divisionUnitaryCentralizerEquiv D hG₀ δ hG q hq) (μF δ))
          (canonicalNormOneAverage ℚ G₀ hG₀ f)) :
    operatorTrace (divisionCanonicalTwistedIntegratedAction D (isDivision_of_divisionRing D) hG φ
        hφI) =
      operatorTrace (canonicalIntegratedAction ℚ G₀ hG₀ f hfI) / 2 := by
  classical
  obtain ⟨-, rd₀, hexpd₀⟩ :=
    divisionCanonicalTwistedTraceExpansion D (isDivision_of_divisionRing D) hG φ hφ hφI
  obtain ⟨-, ru, hexpu⟩ :=
    rationalUnitaryCanonicalTraceExpansion D (isDivision_of_divisionRing D) hG₀ f hf hfI
  let Φ : C_c(AG, ℂ) := ⟨⟨φ, hφ.1.1⟩, hφ.2.1⟩
  let T := unitaryLeastCoordinates D ru
  have hTU : T ⊆ (D.involution.unitary : Set Aˣ) := by
    rintro _ ⟨j, -, rfl⟩
    exact contributingUnitaryRepresentative_mem_unitary D ru j
  obtain ⟨r', δd, hregd, hδd, hT, hexp'⟩ := exists_simpleTraceGeometricExpansion_norm_mem D p tp hG
    Φ hsupp (unitaryReselectionSet (D.involution.unitary : Set Aˣ) T) _ rd₀ hexpd₀
  have hsel (k : Fin r'.count) := unitaryReselectionSet_dichotomies hTU (hT k)
  have hfact : ∀ k, Fact (IsRegular F A (D.involution.twistedNorm (δd k))) :=
    fun k => ⟨hregd k⟩
  have hsignD (k : Fin r'.count) (ha : D.involution.twistedNorm (δd k) ∈ D.involution.unitary) :=
    hsign (δd k) ha (Or.inl ⟨_, r'.contributes k, hδd k⟩)
  choose μC νC νD hμ₁ hμ₂ hμ₃ hadmP using fun j => hadm (r'.representative j)
  have htd := canonicalExpansion_eq_sum_unitaryFibre_half_of_signInvariant D (isDivision_of_divisionRing D) hG S
    fLocal U Φ hfac _ r' hexp' δd hδd μC νC νD (fun j => (hadmP j).1) (fun j => (hadmP j).2)
    (fun k => μF (δd k)) (fun k => νF (δd k)) (fun k => hνF (δd k)) (fun k => νΓF (δd k))
    (fun k => hνΓF (δd k)) hsignD
    (fun k ha => ho (δd k) ((hsel k).2.resolve_left ha))
  have hsignU (δ : Aˣ) [Fact (IsRegular F A (D.involution.twistedNorm δ))] (k : Fin ru.count)
      (hq : (rationalNormOneEquiv D (ru.representative k)).val = D.involution.twistedNorm δ) :=
    hsign δ (twistedNorm_mem_unitary_of_rational D δ hq) (Or.inr ⟨_, ru.contributes k, hq⟩)
  refine geometricSide_eq_half_of_totalWeights D hG₀ hG μF (fun δ => unitaryFibreMeasure D δ (νF δ))
    νΓF hνΓF δd r'.representative hδd _ _ htd ru _ hexpu
    (fun k => hreg (ru.representative k) (ru.contributes k)) (fun δ _ k hq => ?_) hνC
    (fun k => (hsel k).1) (fun δ _ k hq => ?_) (fun k _ hn => ?_) (fun δ _ k hq hn => ?_)
  · obtain ⟨w, hw, -⟩ := hsignU δ k hq
    exact ⟨w, hw⟩
  · rw [unitaryFibreMeasure_of_mem D _ _ (twistedNorm_mem_unitary_of_rational D δ hq)]
    exact hassoc δ _ hq
  · by_cases ha : D.involution.twistedNorm (δd k) ∈ D.involution.unitary
    · let q := (rationalNormOneEquiv D).symm ⟨_, ha⟩
      have hq : (rationalNormOneEquiv D q).val = D.involution.twistedNorm (δd k) :=
        congrArg Subtype.val (MulEquiv.apply_symm_apply _ _)
      obtain ⟨w, hw, -⟩ := hsignD k ha
      rw [unitaryFibreMeasure_of_mem D _ _ ha, hassoc (δd k) q hq]
      apply unitaryContributingTotalWeight_eq_zero_of_no_contributingPrincipal D hG₀ (δd k) hq _ w hw
      intro b hb hc
      obtain ⟨j, hj⟩ := ru.covers b hb
      exact hn j (hc.trans (isConj_coord_of_isTwistedConjugate D hj).symm)
    · exact divisionFibreTotalWeight_unitaryFibreMeasure_of_notMem D _ _ _ ha
  · rw [← hassoc δ _ hq]
    apply divisionFibreTotalWeight_eq_zero_of_no_contributingPrincipal D δ (μF δ) (νF δ) (hνF δ)
      hG _ (hsignU δ k hq)
    intro z hz hc
    obtain ⟨i, hi⟩ := r'.covers z hc
    obtain ⟨k₀, hk₀, hc₀⟩ :=
      exists_mem_divisionFibreRepresentatives_isConj D δd r'.representative hδd hi δ hz
    exact hn k₀ hk₀ hc₀

/-- The twisted trace is half the unitary trace if total weights match at regular unitary
norms, real sign data are available at represented regular unitary norms and real
obstructions hold at rational points of regular fibres with no unitary conjugate. -/
theorem divisionTwistedTrace_eq_half_unitaryTrace_of_unitaryWeights
    (hsign : ∀ (δ : Aˣ) [Fact (IsRegular F A (D.involution.twistedNorm δ))],
      D.involution.twistedNorm δ ∈ D.involution.unitary →
      IsRepresentedTwistedNorm D hG₀ (canonicalNormOneTest F Gd hG ⟨⟨φ, hφ.1.1⟩, hφ.2.1⟩) f δ →
      HasAlgebraChartTwistedData D S fLocal μreal δ)
    (ho : ∀ (δ : Aˣ) [Fact (IsRegular F A (D.involution.twistedNorm δ))],
      (∀ y : Aˣ, y⁻¹ * D.involution.twistedNorm δ * y ∉ D.involution.unitary) →
      ∀ x : Nd, x ∈ Γ → (s).twistedNorm (coord x.val) =
          (s).twistedNorm (baseChangeUnit (Adeles E) δ) → HasObstructedRealFactor D S fLocal x.val)
    (hreg : ∀ q : Γ₀, IsUnitaryContributingPoint D hG₀ f q →
      IsRegular F A ((rationalNormOneEquiv D q : D.involution.unitary) : Aˣ))
    (hνC : ∀ (δ : Aˣ) [Fact (IsRegular F A (D.involution.twistedNorm δ))] (q : Γ₀)
      (hq : ((rationalNormOneEquiv D q : D.involution.unitary) : Aˣ) =
        D.involution.twistedNorm δ),
      ∃ nq : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id N₀) (q : N₀))),
        IsCompatible (twistedCentralizer (MonoidHom.id N₀) (q : N₀))
          (Measure.haar : Measure N₀)
          (Measure.map (divisionUnitaryCentralizerEquiv D hG₀ δ hG q hq) (μF δ)) nq)
    (hassoc : ∀ (δ : Aˣ) [Fact (IsRegular F A (D.involution.twistedNorm δ))] (q : Γ₀)
      (hq : ((rationalNormOneEquiv D q : D.involution.unitary) : Aˣ) =
        D.involution.twistedNorm δ),
      divisionFibreTotalWeight D δ (νF δ) (canonicalNormOneTest F Gd hG ⟨⟨φ, hφ.1.1⟩, hφ.2.1⟩) =
        unitaryContributingTotalWeight D hG₀ δ hq
          (Measure.map (divisionUnitaryCentralizerEquiv D hG₀ δ hG q hq) (μF δ))
          (canonicalNormOneAverage ℚ G₀ hG₀ f)) :
    operatorTrace (divisionCanonicalTwistedIntegratedAction D (isDivision_of_divisionRing D) hG φ
        hφI) =
      operatorTrace (canonicalIntegratedAction ℚ G₀ hG₀ f hfI) / 2 := by
  refine divisionTwistedTrace_eq_half_unitaryTrace_of_signInvariantWeights D hG₀ hG p tp S
    fLocal U φ hφ hφI hfac hsupp f hf hfI μF νF hνF νΓF hνΓF hadm ?_ ho hreg hνC hassoc
  intro δ hδ ha hr
  exact hasRealSignInvariantFibreIntegrals_of_algebraChart D δ (μF δ) (νF δ) (hνF δ)
    hG S fLocal U ⟨⟨φ, hφ.1.1⟩, hφ.2.1⟩ hfac μreal (hsign δ ha hr)

end Langlands.Shimura.HarrisClozel
