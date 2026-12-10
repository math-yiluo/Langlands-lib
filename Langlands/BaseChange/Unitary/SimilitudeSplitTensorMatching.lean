import Batteries.Tactic.OpenPrivate
import Langlands.BaseChange.Unitary.SimilitudeEtaleNormOrbits
import Langlands.BaseChange.Unitary.SimilitudeSplitOrbital
import Langlands.BaseChange.CyclicInductionGaloisCompatibility
import Langlands.Shimura.Unitary.KottwitzSplitChartOrbitalTransport

open private centralizerIdEquiv from Langlands.BaseChange.Unitary.SimilitudeRegularFundamentalLemma

/-! # Orbital matching for split similitude tensors -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Topology Langlands.TraceFormula Langlands.QuotientIntegration
open Langlands.JacquetLanglands (IsRegularSemisimple)
open Langlands.HarmonicAnalysis (SchwartzBruhat)

namespace Langlands.BaseChange.Unitary

attribute [local instance high] SimilitudeModel.borelMeasurableSpace leftQuotientMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace leftQuotient_borelSpace

abbrev generalLinearBorel (S : Type*) [CommRing S] [TopologicalSpace S] (r : ℕ) :
    MeasurableSpace (GeneralLinear r S) := borel _

theorem generalLinear_borelSpace (S : Type*) [CommRing S] [TopologicalSpace S] (r : ℕ) :
    @BorelSpace (GeneralLinear r S) _ (generalLinearBorel S r) :=
  @BorelSpace.mk _ _ (generalLinearBorel S r) rfl

attribute [local instance high] generalLinearBorel
attribute [local instance] generalLinear_borelSpace

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F]

local instance : T2Space F := (LocalFieldData.ofInstances F).fieldT2

/-- General linear Haar over the base field normalized at integral matrix units. -/
abbrev baseIntegralLinearHaar (F : Type*) [Field F] [TopologicalSpace F] [ValuativeRel F]
    [IsNonarchimedeanLocalField F] (r : ℕ) : Measure (GeneralLinear r F) :=
  let T := LocalFieldData.ofInstances F
  let : T2Space F := T.fieldT2
  integralLinearHaar (topology := ‹TopologicalSpace F›) (n := r)
    T.Integers T.isOpen_integers T.isCompact_integers

/-- General linear Haar over the coefficient algebra normalized at integral matrix units. -/
abbrev etaleIntegralLinearHaar (E : UnramifiedEtaleCoordinates F) (r : ℕ) :
    Measure (GeneralLinear r E.L) :=
  let (i : E.I) : T2Space (E.B i) := (E.localData i).fieldT2
  let : T2Space E.L := inferInstanceAs (T2Space (∀ i, E.B i))
  integralLinearHaar (n := r) E.integralCoefficients E.isOpen_integralCoefficients
    E.isCompact_integralCoefficients

variable {n : ℕ} (D : UnramifiedSimilitudeDatum F n)

/-- Two general linear pairs of test functions with concordance in each factor. -/
structure SplitConcordantTensor where
  baseLinear : SchwartzBruhat (GeneralLinear n F)
  baseMultiplier : SchwartzBruhat (GeneralLinear 1 F)
  upperLinear : SchwartzBruhat (GeneralLinear n D.extension.L)
  upperMultiplier : SchwartzBruhat (GeneralLinear 1 D.extension.L)
  linearConcordant : AreConcordant D.generator D.degree (baseIntegralLinearHaar F n)
    (etaleIntegralLinearHaar D.extension n) upperLinear baseLinear
  multiplierConcordant : AreConcordant D.generator D.degree (baseIntegralLinearHaar F 1)
    (etaleIntegralLinearHaar D.extension 1) upperMultiplier baseMultiplier

namespace SplitConcordantTensor

variable {D} (t : SplitConcordantTensor D) (P : D.base.SplitCoefficients)

/-- The product test function in the base split chart. -/
def baseFunction (g : D.base.G) : ℂ :=
  t.baseLinear (P.groupLinearEquiv g).1 * t.baseMultiplier (P.groupLinearEquiv g).2

/-- The product test function in the upper split chart. -/
def upperFunction (g : D.upper.G) : ℂ :=
  let p := (D.upperSplitCoefficients P).groupLinearEquiv g
  t.upperLinear p.1 * t.upperMultiplier p.2

end SplitConcordantTensor

namespace UnramifiedSimilitudeDatum

variable [NeZero n] (P : D.base.SplitCoefficients)

local notation "E" => D.extension
local notation "Q" => D.upperSplitCoefficients P
local notation "eF" => P.groupLinearEquiv
local notation "eL" => SimilitudeModel.SplitCoefficients.groupLinearEquiv (D.upperSplitCoefficients P)
local notation "idF" => MonoidHom.id D.base.G
local notation "σ" => D.action.toMonoidHom

local instance (i : (E).I) : T2Space ((E).B i) := ((E).localData i).fieldT2
local instance : T2Space (E).L := inferInstanceAs (T2Space (∀ i, (E).B i))
local instance (r : ℕ) : LocallyCompactSpace (GeneralLinear r F) :=
  LocalFieldTopology.generalLinear_locallyCompactSpace F r
local instance (r : ℕ) : SecondCountableTopology (GeneralLinear r F) :=
  LocalFieldTopology.generalLinear_secondCountableTopology F r
local instance (r : ℕ) : LocallyCompactSpace (GeneralLinear r (E).L) := (E).linear_locallyCompactSpace r
local instance (r : ℕ) : SecondCountableTopology (GeneralLinear r (E).L) :=
  (E).linear_secondCountableTopology r
local instance : IsModuleTopology F (E).L := (E).isModuleTopology

omit [NeZero n] in
theorem splitAmbientProjection_ambientExtend (h : D.base.H) :
    (Q).ambientProjection (D.ambientExtend h) =
      Langlands.BaseChange.baseChange F (E).L n (P.ambientProjection h) := by
  apply Units.ext
  refine Matrix.ext fun i j => ?_
  rw [SimilitudeModel.SplitCoefficients.ambientProjection_val_apply]
  exact congrArg Prod.fst (D.upperSplitCoefficients_extend P (fun w => h.val w i j))

omit [NeZero n] in
theorem isRegularSemisimple_splitCoordinates {γ x : D.base.G}
    (hγ : D.base.IsRegularSemisimple γ) (hx : D.base.IsStablyConjugate γ x) :
    IsRegularSemisimple (eF x).1 ∧ IsRegularSemisimple (eF x).2 := by
  obtain ⟨a, ha⟩ := (P.isStablyConjugate_iff_conj γ x).mp hx
  have h := congrArg (fun y : D.base.G => (eF y).1) ha
  change (eF (a * γ * a⁻¹)).1 = (eF x).1 at h
  simp only [map_mul, map_inv, Prod.fst_mul, Prod.fst_inv] at h
  refine ⟨?_, Langlands.Shimura.KottwitzLocal.isRegularSemisimple_generalLinear_one _⟩
  rw [← h, ← inv_inv ((eF a).1 : GeneralLinear n F)]
  exact (isRegularSemisimple_conj_iff (eF a).1⁻¹ (eF γ).1).mpr
    (P.isRegularSemisimple_fst hγ)

omit [NeZero n] in
private theorem baseTwist_product (p : GeneralLinear n F × GeneralLinear 1 F) :
    idF ((eF).symm p) =
      (eF).symm ((MonoidHom.id (GeneralLinear n F)) p.1, (MonoidHom.id (GeneralLinear 1 F)) p.2) :=
  rfl

private theorem upperTwist_product (p : GeneralLinear n (E).L × GeneralLinear 1 (E).L) :
    σ ((eL).symm p) =
      (eL).symm (entrywiseAut D.generator n p.1, entrywiseAut D.generator 1 p.2) := by
  apply (eL).injective
  change eL (D.action ((eL).symm p)) = _
  simp only [D.splitGroupLinearEquiv_action P, ContinuousMulEquiv.apply_symm_apply]
  rfl

private theorem regularNorm_fst (γ x : D.base.G) (δ : D.upper.G)
    (hF : D.base.H) (hhF : MulAut.conj hF (D.base.matrixUnit γ) = D.base.matrixUnit x)
    (hL : D.upper.H)
    (hhL : MulAut.conj hL (D.upper.matrixUnit (D.baseChange γ)) = D.upper.matrixUnit (D.norm δ)) :
    let z := (Q).ambientProjection (hL * (D.ambientExtend hF)⁻¹)
    z⁻¹ * cyclicNorm D.generator D.degree (eL δ).1 * z =
      Langlands.BaseChange.baseChange F (E).L n (eF x).1 := by
  let z := (Q).ambientProjection (hL * (D.ambientExtend hF)⁻¹)
  have he := congrArg D.ambientExtend hhF
  simp only [MulAut.conj_apply, map_mul, map_inv, ← D.baseChange_matrixUnit] at he
  have hh : MulAut.conj (hL * (D.ambientExtend hF)⁻¹)
      (D.upper.matrixUnit (D.baseChange x)) = D.upper.matrixUnit (D.norm δ) := by
    rw [← hhL, MulAut.conj_apply, MulAut.conj_apply, ← he]
    group
  rw [MulAut.conj_apply] at hh
  have h := congrArg (Q).ambientProjection hh
  simp only [map_mul, map_inv] at h
  have hz : z = (Q).ambientProjection hL * ((Q).ambientProjection (D.ambientExtend hF))⁻¹ := by
    simp only [z, map_mul, map_inv]
  rw [← hz] at h
  change z * (eL (D.baseChange x)).1 * z⁻¹ = (eL (D.norm δ)).1 at h
  have hbase := congrArg Prod.fst (D.splitGroupLinearEquiv_baseChange P x)
  change (eL (D.baseChange x)).1 = Langlands.BaseChange.baseChange F (E).L n (eF x).1 at hbase
  have hn : (eL (D.norm δ)).1 = cyclicNorm D.generator D.degree (eL δ).1 :=
    D.splitGroupEquiv_norm_fst P δ
  change z⁻¹ * cyclicNorm D.generator D.degree (eL δ).1 * z = _
  rw [← hn, ← h, ← hbase]
  group

private theorem regularNorm_snd {γ x : D.base.G} {δ : D.upper.G}
    (hx : D.base.IsStablyConjugate γ x) (hδ : D.IsNormOf γ δ) :
    cyclicNorm D.generator D.degree (eL δ).2 =
      Langlands.BaseChange.baseChange F (E).L 1 (eF x).2 := by
  have h := (D.isNormAssociated_scalarGeneralLinear_iff P (D.upper.multiplier δ)
    (D.base.multiplier x)).mpr (hx.1.symm.trans hδ.1)
  obtain ⟨a, ha⟩ := h
  change a⁻¹ * cyclicNorm D.generator D.degree (eL δ).2 * a =
    Langlands.BaseChange.baseChange F (E).L 1 (eF x).2 at ha
  apply (scalarGeneralLinear (E).L).symm.injective
  rw [← ha, map_mul, map_mul, map_inv, mul_right_comm, inv_mul_cancel, one_mul]

omit [NeZero n] in
private theorem centralizerToTrivialTwisted_val (x : D.base.G) (t : D.base.centralizer x) :
    (centralizerIdEquiv D.base x t).val = t.val := by
  have aux (H J : Subgroup D.base.G) (h : H = J) (t : H) :
      ((by rw [← h] : H ≃ₜ* J) t).val = t.val := by subst J; rfl
  exact aux _ _ (twistedCentralizer_id x).symm t

set_option maxHeartbeats 800000 in
private theorem compare_centralizer_coordinates {γ x : D.base.G} {δ : D.upper.G}
    (hγ : D.base.IsRegularSemisimple γ) (hx : D.base.IsStablyConjugate γ x)
    (hδ : D.IsNormOf γ δ) (hF : D.base.H)
    (hhF : MulAut.conj hF (D.base.matrixUnit γ) = D.base.matrixUnit x)
    (hL : D.upper.H)
    (hhL : MulAut.conj hL (D.upper.matrixUnit (D.baseChange γ)) = D.upper.matrixUnit (D.norm δ))
    (t : D.base.centralizer γ) :
    let a := D.base.centralizerConj hγ hF hhF hx.1 t
    let b := D.twistedCentralizerConj hγ hL hhL hδ.1 t
    let z := (Q).ambientProjection (hL * (D.ambientExtend hF)⁻¹)
    (eL b.val).1 = z * Langlands.BaseChange.baseChange F (E).L n (eF a.val).1 * z⁻¹ ∧
      (eL b.val).2 = Langlands.BaseChange.baseChange F (E).L 1 (eF a.val).2 := by
  let a := D.base.centralizerConj hγ hF hhF hx.1 t
  let b := D.twistedCentralizerConj hγ hL hhL hδ.1 t
  let z := (Q).ambientProjection (hL * (D.ambientExtend hF)⁻¹)
  change (eL b.val).1 = z * Langlands.BaseChange.baseChange F (E).L n (eF a.val).1 * z⁻¹ ∧
    (eL b.val).2 = Langlands.BaseChange.baseChange F (E).L 1 (eF a.val).2
  constructor
  · have ha : (eF a.val).1 = P.ambientProjection (MulAut.conj hF (D.base.matrixUnit t.val)) :=
      congrArg P.ambientProjection (D.base.centralizerConj_matrixUnit hγ hF hhF hx.1 t)
    have hb : (eL b.val).1 =
        (Q).ambientProjection (MulAut.conj hL (D.ambientExtend (D.base.matrixUnit t.val))) :=
      congrArg (Q).ambientProjection (D.twistedCentralizerConj_matrixUnit hγ hL hhL hδ.1 t)
    rw [ha, hb, ← D.splitAmbientProjection_ambientExtend P]
    simp only [z, MulAut.conj_apply, map_mul, map_inv]
    group
  · rfl

set_option maxHeartbeats 900000 in
/-- Concordance in the two factors gives matching of the tensor through the prescribed
ordinary and twisted centralizer transports. -/
theorem splitTensor_twistedMatchingVia (t : SplitConcordantTensor D)
    {γ x : D.base.G} {δ : D.upper.G}
    (hγ : D.base.IsRegularSemisimple γ) (hx : D.base.IsStablyConjugate γ x)
    (hδ : D.IsNormOf γ δ) (hF : D.base.H)
    (hhF : MulAut.conj hF (D.base.matrixUnit γ) = D.base.matrixUnit x)
    (hL : D.upper.H)
    (hhL : MulAut.conj hL (D.upper.matrixUnit (D.baseChange γ)) = D.upper.matrixUnit (D.norm δ)) :
    TwistedMatchingVia idF σ x δ
      (((D.base.centralizerConj hγ hF hhF hx.1).trans
        (centralizerIdEquiv D.base x)).symm.trans
          (D.twistedCentralizerConj hγ hL hhL hδ.1))
      D.base.normalizedHaar D.upper.normalizedHaar (t.baseFunction P) (t.upperFunction P) := by
  let eγF := (D.base.centralizerConj hγ hF hhF hx.1).trans
    (centralizerIdEquiv D.base x)
  let eγL : D.base.centralizer γ ≃ₜ* twistedCentralizer σ δ :=
    D.twistedCentralizerConj hγ hL hhL hδ.1
  let T := LocalFieldData.ofInstances F
  let : SecondCountableTopology D.base.G := (eF).toHomeomorph.secondCountableTopology
  let : SecondCountableTopology D.upper.G := (eL).toHomeomorph.secondCountableTopology
  let (r : ℕ) : (baseIntegralLinearHaar F r).IsMulRightInvariant :=
    generalLinear_isMulRightInvariant F r _
  let (r : ℕ) : (etaleIntegralLinearHaar E r).IsMulRightInvariant :=
    (E).integralLinearHaar_isMulRightInvariant r
  let z := (Q).ambientProjection (hL * (D.ambientExtend hF)⁻¹)
  have hs := D.isRegularSemisimple_splitCoordinates P hγ hx
  have hn := D.regularNorm_fst P γ x δ hF hhF hL hhL
  have hn₁ : (1 : GeneralLinear 1 (E).L)⁻¹ * cyclicNorm D.generator D.degree (eL δ).2 * 1 =
      Langlands.BaseChange.baseChange F (E).L 1 (eF x).2 := by
    simpa only [inv_one, one_mul, mul_one] using D.regularNorm_snd P hx hδ
  let Ψ₁ := (E).normAssociatedCentralizerEquiv D.cyclic hs.1 z hn
  let Ψ₂ := (E).normAssociatedCentralizerEquiv D.cyclic hs.2 1 hn₁
  have hm₁ := (E).twistedMatchingVia_of_areConcordant D.cyclic hs.1 z hn t.linearConcordant
    t.baseLinear.locallyConstant.continuous t.baseLinear.hasCompactSupport
    t.upperLinear.locallyConstant.continuous t.upperLinear.hasCompactSupport
  have hm₂ := (E).twistedMatchingVia_of_areConcordant D.cyclic hs.2 1 hn₁ t.multiplierConcordant
    t.baseMultiplier.locallyConstant.continuous t.baseMultiplier.hasCompactSupport
    t.upperMultiplier.locallyConstant.continuous t.upperMultiplier.hasCompactSupport
  let θ₁ := MonoidHom.id (GeneralLinear n F)
  let θ₂ := MonoidHom.id (GeneralLinear 1 F)
  let σ₁ := (entrywiseAut D.generator n).toMonoidHom
  let σ₂ := (entrywiseAut D.generator 1).toMonoidHom
  let Ψ := productTwistedCentralizerEquiv (eF).symm (eL).symm θ₁ θ₂ idF σ₁ σ₂ σ
    (D.baseTwist_product P) (D.upperTwist_product P) x δ Ψ₁ Ψ₂
  have hc₁ (u v : glCentralizer (eF x).1) : u * v = v * u :=
    Subtype.ext (commute_of_mem_glCentralizer_of_isRegularSemisimple hs.1 u.property v.property).eq
  have hc₂ (u v : glCentralizer (eF x).2) : u * v = v * u :=
    Subtype.ext (commute_of_mem_glCentralizer_of_isRegularSemisimple hs.2 u.property v.property).eq
  have hm := TwistedMatchingVia.prod (D := (eF).symm) (D' := (eL).symm)
    (θ₁ := θ₁) (θ₂ := θ₂) (θ := idF) (θ₁' := σ₁) (θ₂' := σ₂) (θ' := σ)
    (hθ := D.baseTwist_product P) (hθ' := D.upperTwist_product P) (δ := x) (δ' := δ)
    (Ψ₁ := Ψ₁) (Ψ₂ := Ψ₂)
    continuous_id continuous_id continuous_id
    (continuous_entrywiseAut_of_isModuleTopology D.generator n)
    (continuous_entrywiseAut_of_isModuleTopology D.generator 1)
    (D.continuous_action_of_split P) hm₁ hm₂ hc₁ hc₂
  have hΨ : Ψ = eγF.symm.trans eγL := by
    apply ContinuousMulEquiv.ext
    intro u
    apply Subtype.ext
    let v := eγF.symm u
    have hv : eγF v = u := eγF.apply_symm_apply u
    have hv' : (D.base.centralizerConj hγ hF hhF hx.1 v).val = u.val := by
      rw [← hv]
      exact (D.centralizerToTrivialTwisted_val x _).symm
    apply (eL).injective
    obtain ⟨h₁, h₂, he⟩ := productTwistedCentralizerEquiv_apply (eF).symm (eL).symm θ₁ θ₂ idF σ₁ σ₂ σ
      (D.baseTwist_product P) (D.upperTwist_product P) x δ Ψ₁ Ψ₂ u
    have he' : (Ψ u).val = (eL).symm ((Ψ₁ ⟨_, h₁⟩).val, (Ψ₂ ⟨_, h₂⟩).val) := he
    change eL (Ψ u).val = eL (eγL v).val
    rw [he', (eL).apply_symm_apply]
    have hcoords := D.compare_centralizer_coordinates P hγ hx hδ hF hhF hL hhL v
    change (eL (eγL v).val).1 =
        z * Langlands.BaseChange.baseChange F (E).L n (eF (D.base.centralizerConj hγ hF hhF hx.1 v).val).1 *
          z⁻¹ ∧
      (eL (eγL v).val).2 =
        Langlands.BaseChange.baseChange F (E).L 1 (eF (D.base.centralizerConj hγ hF hhF hx.1 v).val).2
      at hcoords
    rw [hv'] at hcoords
    exact Prod.ext hcoords.1.symm
      (by change 1 * Langlands.BaseChange.baseChange F (E).L 1 (eF u.val).2 * 1⁻¹ = _
          simpa only [inv_one, one_mul, mul_one] using hcoords.2.symm)
  change TwistedMatchingVia idF σ x δ (eγF.symm.trans eγL) _ _ _ _
  rw [← hΨ, P.normalizedHaar_eq_prod_linear T.Integers (HasCompactPowers.iff_mem_integers T)
    T.isOpen_integers T.isCompact_integers,
    (Q).normalizedHaar_eq_prod_linear (E).integralCoefficients (E).hasCompactPowers_iff
      (E).isOpen_integralCoefficients (E).isCompact_integralCoefficients]
  exact hm

end UnramifiedSimilitudeDatum

end Langlands.BaseChange.Unitary
