import Langlands.Representation.RealReductive.RegularOrbitalConstantTermStatement
import Langlands.Representation.RealReductive.RegularCartanOrbitalMeasureProof
import Langlands.Representation.RealReductive.RegularCartanLeviDescentProof
import Langlands.Representation.RealReductive.ParabolicNilradicalLangInjective
import Langlands.Group.GL.LeviCentralQuotientMeasure
import Langlands.Group.OpenHomLeftQuotient
import Langlands.Representation.RealReductive.CartanConjugationFormula

/-! # Reduction of the regular orbital integral to the averaged constant term -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

open MeasureTheory MeasureTheory.Measure Langlands.QuotientIntegration Langlands.TraceFormula Set
open scoped ENNReal
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G}

namespace ParabolicPair

variable (P : ParabolicPair R)

local notation "N" => P.nilradicalSubgroup
local notation "K" => R.maximalCompact
local notation "ιK" => Subgroup.inclusion R.maximalCompact_le_zeroGroup
local notation "ιN" => Subgroup.inclusion P.nilradicalSubgroup_le_zeroGroup
local notation "κ" => R.maximalCompactHaar

variable [MeasurableSpace P.nilradicalSubgroup] [BorelSpace P.nilradicalSubgroup] (μN : Measure P.nilradicalSubgroup) [μN.IsHaarMeasure]

private theorem constantTerm_norm (z : P.leviSlice) (f : R.zeroGroup → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hfc : Continuous f) (hfs : HasCompactSupport f) :
    ‖P.constantTerm μN (R.conjugationAverage (fun x => (f x : ℂ))) z‖ₑ =
      ENNReal.ofReal (Real.exp (-P.rho (P.splitCoord ⟨((z : R.zeroGroup) : G), z.2⟩))) *
      ∫⁻ n, ∫⁻ k, ‖f (ιK k * (ιN n * (z : R.zeroGroup)) * (ιK k)⁻¹)‖ₑ ∂κ ∂μN := by
  have := R.t2Space
  have := R.secondCountableTopology
  have : CompactSpace K := isCompact_iff_compactSpace.mp R.isCompact_maximalCompact
  have : SecondCountableTopology K := TopologicalSpace.Subtype.secondCountableTopology _
  have : SecondCountableTopology N := TopologicalSpace.Subtype.secondCountableTopology _
  have : LocallyCompactSpace N := P.nilradicalExpHomeomorph.locallyCompactSpace_iff.mp inferInstance
  let F := fun p : N × K => f (ιK p.2 * (ιN p.1 * (z : R.zeroGroup)) * (ιK p.2)⁻¹)
  have hK : Continuous ιK := continuous_subtype_val.subtype_mk _
  have hN : Continuous ιN := continuous_subtype_val.subtype_mk _
  have hF : Continuous F := by unfold F; fun_prop
  have hNc : IsClosed (N : Set G) := by
    convert P.isClosed_contractUnits.preimage R.isEmbedding.continuous using 1
    ext n
    exact P.toUnits_mem_contractUnits_iff.symm
  let ψ := fun p : K × R.zeroGroup => (p.1 : G)⁻¹ * (p.2 : G) * p.1 * ((z : R.zeroGroup) : G)⁻¹
  have hc : IsCompact (ψ '' (univ ×ˢ tsupport f)) :=
    (isCompact_univ.prod hfs).image (by unfold ψ; fun_prop)
  have hS : HasCompactSupport F := by
    apply HasCompactSupport.of_support_subset_isCompact
      ((hNc.isClosedEmbedding_subtypeVal.isCompact_preimage hc).prod (isCompact_univ (X := K)))
    rintro ⟨n,k⟩ hp
    refine ⟨⟨(k, ιK k * (ιN n * (z : R.zeroGroup)) * (ιK k)⁻¹),
      ⟨mem_univ _, subset_tsupport f hp⟩, ?_⟩, mem_univ _⟩
    change (k : G)⁻¹ * ((k : G) * ((n : G) * ((z : R.zeroGroup) : G)) * (k : G)⁻¹) * k *
      ((z : R.zeroGroup) : G)⁻¹ = n
    group
  have hi := hF.integrable_of_hasCompactSupport (μ := μN.prod κ) hS
  have hEq : P.constantTerm μN (R.conjugationAverage (fun x => (f x : ℂ))) z =
      ((Real.exp (-P.rho (P.splitCoord ⟨((z : R.zeroGroup) : G), z.2⟩)) *
        ∫ p, F p ∂(μN.prod κ) : ℝ) : ℂ) := by
    rw [constantTerm, Complex.ofReal_mul, integral_prod _ hi, ← integral_complex_ofReal]
    congr 1
    apply integral_congr_ae
    filter_upwards with n
    rw [← integral_complex_ofReal]
    rfl
  have hpos : ∀ p, 0 ≤ F p := fun _ => hf _
  rw [hEq, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le
    (integral_nonneg hpos))]
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ hpos), lintegral_prod _ hF.measurable.ennreal_ofReal.aemeasurable]
  simp only [F, Real.enorm_eq_ofReal (hf _)]

private def asLevi (z : P.leviSlice) : P.leviSubgroup := ⟨((z : R.zeroGroup) : G), z.2⟩

private def orbitalFactor (z : P.leviSubgroup) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-P.rho (P.splitCoord z))) *
    ENNReal.ofReal (P.nilradicalLangJacobian z⁻¹)

omit [MeasurableSpace P.nilradicalSubgroup] [BorelSpace P.nilradicalSubgroup] in
private theorem orbitalFactor_pos (hI : R.IsInnerType) (z : P.leviSubgroup)
    (hz : R.IsRegular (z : G)) : P.orbitalFactor z ≠ 0 ∧ P.orbitalFactor z ≠ ⊤ := by
  have hj : 0 < P.nilradicalLangJacobian z⁻¹ := by
    rw [nilradicalLangJacobian, abs_pos, ne_eq, LinearMap.det_eq_zero_iff_ker_ne_bot, not_ne_iff]
    exact LinearMap.ker_eq_bot.mpr (P.injective_nilradicalLangLinear_inv_of_innerType hI z hz)
  exact ⟨mul_ne_zero (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    (ENNReal.ofReal_pos.mpr hj).ne', ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩

private theorem constantTerm_norm_orbital (hI : R.IsInnerType) (z : P.leviSlice)
    (hz : R.IsRegular ((z : R.zeroGroup) : G)) (f : R.zeroGroup → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hfc : Continuous f) (hfs : HasCompactSupport f) :
    ‖P.constantTerm μN (R.conjugationAverage (fun x => (f x : ℂ))) z‖ₑ =
      P.orbitalFactor (P.asLevi z) * ∫⁻ p, ‖f ((P.nilradicalCompactMul p)⁻¹ *
        (z : R.zeroGroup) * P.nilradicalCompactMul p)‖ₑ ∂μN.prod κ := by
  have := R.t2Space
  have := R.secondCountableTopology
  have : CompactSpace K := isCompact_iff_compactSpace.mp R.isCompact_maximalCompact
  have : SecondCountableTopology K := TopologicalSpace.Subtype.secondCountableTopology _
  have : SecondCountableTopology N := TopologicalSpace.Subtype.secondCountableTopology _
  have : LocallyCompactSpace N := P.nilradicalExpHomeomorph.locallyCompactSpace_iff.mp inferInstance
  have : μN.IsMulRightInvariant := P.isMulRightInvariant_nilradical μN
  have : μN.IsInvInvariant := Langlands.isInvInvariant_of_isMulRightInvariant μN
  have : IsInvInvariant κ := Langlands.isInvInvariant_of_isMulRightInvariant κ
  let F := fun n : N => ∫⁻ k, ‖f (ιK k * (ιN n * (z : R.zeroGroup)) * (ιK k)⁻¹)‖ₑ ∂κ
  let B := fun p : N × K => ‖f ((P.nilradicalCompactMul p)⁻¹ * (z : R.zeroGroup) *
    P.nilradicalCompactMul p)‖ₑ
  have hB : Measurable B := by
    have := P.continuous_nilradicalCompactMul
    unfold B
    exact (hfc.comp ((this.inv.mul continuous_const).mul this)).enorm.measurable
  rw [P.constantTerm_norm μN z f hf hfc hfs, orbitalFactor, mul_assoc,
    lintegral_prod B hB.aemeasurable]
  apply congrArg (_ * ·)
  rw [← lintegral_inv_eq_self (μ := μN) F,
    P.lintegral_nilradicalLangSubstitution_of_injective μN (P.asLevi z)⁻¹
      (P.injective_nilradicalLangLinear_inv_of_innerType hI _ hz)]
  apply congrArg (_ * ·)
  rw [← lintegral_inv_eq_self (μ := μN) (fun n => ∫⁻ k, B (n,k) ∂κ)]
  apply lintegral_congr
  intro u
  rw [← lintegral_inv_eq_self (μ := κ) (fun k => B (u⁻¹,k))]
  apply lintegral_congr
  intro k
  apply congrArg (fun x => ‖f x‖ₑ)
  apply Subtype.ext
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_inclusion, coe_nilradicalLangMap,
    coe_nilradicalCompactMul]
  change (k : G) * ((((z : R.zeroGroup) : G)⁻¹⁻¹ * u * ((z : R.zeroGroup) : G)⁻¹ *
    (u : G)⁻¹)⁻¹ * ((z : R.zeroGroup) : G)) * (k : G)⁻¹ = _
  group

omit [MeasurableSpace P.nilradicalSubgroup] [BorelSpace P.nilradicalSubgroup] in
private theorem orbitalFactor_conj (a z : P.leviSubgroup) :
    P.orbitalFactor (a * z * a⁻¹) = P.orbitalFactor z := by
  have h : P.splitCoord (a * z * a⁻¹) = P.splitCoord z := by
    rw [P.splitCoord_mul, P.splitCoord_mul, add_comm (P.splitCoord a), add_assoc,
      ← P.splitCoord_mul, mul_inv_cancel, P.splitCoord_of_mem (m := 1) P.zeroLeviSubgroup.one_mem, add_zero]
  rw [orbitalFactor, h, show (a * z * a⁻¹)⁻¹ = a * z⁻¹ * a⁻¹ by group,
    P.nilradicalLangJacobian_conjugate]
  rfl

private theorem constantTerm_norm_conj (hI : R.IsInnerType) (γ : R.zeroGroup)
    (t : P.leviGroup.zeroGroup) (Y : P.splitZeroPart)
    (he : γ = (P.leviZeroToSlice t * P.splitZeroExp Y : P.leviSlice).val)
    (hr : R.IsRegular (γ : G)) (f : R.zeroGroup → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hfc : Continuous f) (hfs : HasCompactSupport f)
    (m : P.leviGroup.zeroGroup) :
    ‖P.constantTerm μN (R.conjugationAverage (fun x => (f x : ℂ)))
      (P.leviZeroToSlice (m⁻¹ * t * m) * P.splitZeroExp Y)‖ₑ =
      P.orbitalFactor (P.asLevi (P.leviZeroToSlice t * P.splitZeroExp Y)) *
        ∫⁻ p, ‖f ((P.leviZeroInclusion m * P.nilradicalCompactMul p)⁻¹ * γ *
          (P.leviZeroInclusion m * P.nilradicalCompactMul p))‖ₑ ∂μN.prod κ := by
  let z := P.leviZeroToSlice (m⁻¹ * t * m) * P.splitZeroExp Y
  let a := (m : P.leviSubgroup)⁻¹
  have hc : P.asLevi z = a * P.asLevi (P.leviZeroToSlice t * P.splitZeroExp Y) * a⁻¹ := by
    change (m : P.leviSubgroup)⁻¹ * t * m * P.splitPartExp Y =
      (m : P.leviSubgroup)⁻¹ * ((t : P.leviSubgroup) * P.splitPartExp Y) * (m : P.leviSubgroup)⁻¹⁻¹
    rw [inv_inv, mul_assoc _ (m : P.leviSubgroup), (P.commute_splitPartExp _ _).eq]
    simp only [mul_assoc]
  have he' : (z : R.zeroGroup) = (P.leviZeroInclusion m)⁻¹ * γ * P.leviZeroInclusion m := by
    rw [he]
    apply Subtype.ext
    unfold a at hc
    rw [inv_inv] at hc
    exact congrArg (fun x : P.leviSubgroup => (x : G)) hc
  have hz : R.IsRegular ((z : R.zeroGroup) : G) := by
    rw [he']
    simpa only [Subgroup.coe_mul, Subgroup.coe_inv, inv_inv] using
      (R.isRegular_conjugate_iff ((P.leviZeroInclusion m : R.zeroGroup) : G)⁻¹ _).mpr hr
  rw [P.constantTerm_norm_orbital μN hI z hz f hf hfc hfs, hc, P.orbitalFactor_conj, he']
  simp only [mul_inv_rev, mul_assoc]

end ParabolicPair

private theorem transport_orbital (hI : R.IsInnerType) (g γ : R.zeroGroup)
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] (measures : OrbitalMeasureData μ γ) :
    ∃ m : OrbitalMeasureData μ (g * γ * g⁻¹), ∀ f : R.zeroGroup → ℝ,
      ∫⁻ q, ‖twistedOrbitFunction (MonoidHom.id R.zeroGroup) γ f q‖ₑ ∂measures.quotient =
        ∫⁻ q, ‖twistedOrbitFunction (MonoidHom.id R.zeroGroup) (g * γ * g⁻¹) f q‖ₑ ∂m.quotient := by
  let H := twistedCentralizer (MonoidHom.id R.zeroGroup) γ
  let K := twistedCentralizer (MonoidHom.id R.zeroGroup) (g * γ * g⁻¹)
  let μH := measures.centralizer
  let ν := measures.quotient
  have : μH.IsHaarMeasure := measures.haar
  have : IsMulRightInvariant μH := measures.rightInvariant
  let e : R.zeroGroup ≃ₜ* R.zeroGroup :=
    { toMulEquiv := MulAut.conj g
      continuous_toFun := by
        change Continuous fun x => g * x * g⁻¹
        fun_prop
      continuous_invFun := by
        change Continuous fun x => g⁻¹ * x * g
        fun_prop }
  have he (x : R.zeroGroup) : e x ∈ K ↔ x ∈ H := by
    unfold H K
    rw [twistedCentralizer_id, twistedCentralizer_id, Subgroup.mem_centralizer_singleton_iff,
      Subgroup.mem_centralizer_singleton_iff]
    change e x * e γ = e γ * e x ↔ _
    rw [← map_mul, ← map_mul, e.injective.eq_iff]
  let eH := subgroupContinuousMulEquiv e H K he
  have hcomap : H = K.comap e.toMonoidHom := Subgroup.ext fun x => (he x).symm
  let eQ := leftQuotientHomeomorphOfOpenHom e.toMonoidHom H K hcomap e.continuous
    e.toHomeomorph.isOpenMap
    (fun y => ⟨e.symm y, by
      change y * (e (e.symm y))⁻¹ ∈ K
      rw [e.apply_symm_apply, mul_inv_cancel]
      exact K.one_mem⟩)
  have heQ (x : R.zeroGroup) : eQ (leftQuotientMap H x) = leftQuotientMap K (e x) := rfl
  let : T2Space G := R.t2Space
  let : LocallyCompactSpace R.zeroGroup := R.locallyCompactSpace_zeroGroup
  let : SecondCountableTopology R.zeroGroup := R.secondCountableTopology_zeroGroup
  let : IsMulRightInvariant μ :=
    R.isMulRightInvariant_zeroGroup_haar hI μ
  have hμ : Measure.map e μ = μ := by
    change Measure.map ((fun x : R.zeroGroup => x * g⁻¹) ∘ fun x => g * x) μ = μ
    rw [← Measure.map_map (measurable_mul_const _) (measurable_const_mul _),
      map_mul_left_eq_self, map_mul_right_eq_self]
  let μK : Measure K := Measure.map eH μH
  let νK : Measure (LeftQuotient K) := Measure.map eQ ν
  let : μK.IsHaarMeasure := eH.isHaarMeasure_map (μ := μH)
  let : IsMulRightInvariant μK := isMulRightInvariant_map eH μH
  have hνK : IsCompatible K μ μK νK := by
    rw [← hμ]
    exact isCompatible_map_equiv e H K eH (fun _ => rfl) eQ heQ μ μH ν measures.compatible
  refine ⟨⟨μK, νK, hνK⟩, fun f => ?_⟩
  let F := fun q => ‖twistedOrbitFunction (MonoidHom.id R.zeroGroup) (g * γ * g⁻¹) f q‖ₑ
  have ht (q : LeftQuotient H) : ‖twistedOrbitFunction (MonoidHom.id R.zeroGroup) γ f q‖ₑ =
      F (rightTranslate K g (eQ q)) := by
    induction q using Quotient.inductionOn with
    | h x =>
      change ‖f (x⁻¹ * γ * x)‖ₑ = ‖f ((e x * g)⁻¹ * (g * γ * g⁻¹) * (e x * g))‖ₑ
      apply congrArg (fun y => ‖f y‖ₑ)
      change x⁻¹ * γ * x = (g * x * g⁻¹ * g)⁻¹ * (g * γ * g⁻¹) * (g * x * g⁻¹ * g)
      group
  simp_rw [ht]
  calc
    (∫⁻ q, F (rightTranslate K g (eQ q)) ∂ν) = ∫⁻ q, F (rightTranslate K g q) ∂νK :=
      (lintegral_map_equiv (μ := ν) (fun q => F (rightTranslate K g q)) eQ.toMeasurableEquiv).symm
    _ = ∫⁻ q, F q ∂νK := (hνK.right_invariant g).lintegral_comp_emb
      (rightTranslate K g).toMeasurableEquiv.measurableEmbedding F


/-- Reduction to the elliptic conjugation integral of the averaged constant term. -/
theorem regularOrbitalConstantTerm (R : RealReductiveGroup A G) :
    RegularOrbitalConstantTermStatement R := by
  intro hI γ hr
  obtain ⟨g, hg⟩ := R.exists_thetaStable_fixed_of_innerType hI hr
  let δ := g * γ * g⁻¹
  let 𝔥 := R.fixedSubalgebra (δ : G)
  have hδ : R.IsRegular (δ : G) := (R.isRegular_conjugate_iff g γ).mpr hr
  have hm : δ ∈ R.cartanSubgroup 𝔥 :=
    R.mem_cartanSubgroup.mpr fun _ hX => R.mem_fixedSubalgebra.mp hX
  obtain ⟨P, -, hs, hP⟩ := (regularCartanLeviDescent R hI 𝔥).2 hg
  obtain ⟨t, y, -, ht, he⟩ := hP δ hm hδ
  let Y : P.splitZeroPart := ⟨y.val.toAdd, P.splitPartSlice_mem_splitZeroPart y⟩
  let z := P.leviZeroToSlice t * P.splitZeroExp Y
  have he' : δ = (z : R.zeroGroup) := he
  have hz : R.IsRegular (P.asLevi z : G) := by
    change R.IsRegular ((z : R.zeroGroup) : G)
    rw [← he']
    exact hδ
  let b := P.orbitalFactor (P.asLevi z)
  obtain ⟨hb, hb'⟩ := P.orbitalFactor_pos hI _ hz
  refine ⟨P, t, Y, P.leviGroup_isInnerType adjointTorusCentralizerStatement hI, ht, ?_⟩
  intro μ hμ measures μL hL _ _ μN hN
  obtain ⟨mδ, htr⟩ := transport_orbital hI g γ μ measures
  obtain ⟨c, hc, hc', hcμ⟩ :=
    (regularCartanOrbitalMeasure R P).2 hI 𝔥 hg hs δ hm hδ μ hμ mδ μL hL μN hN
  refine ⟨c * b⁻¹, mul_ne_zero hc (ENNReal.inv_ne_zero.mpr hb'),
    ENNReal.mul_ne_top hc' (ENNReal.inv_ne_top.mpr hb), ?_⟩
  intro f hf hfc hfs
  have := R.t2Space
  have := R.secondCountableTopology
  have := P.leviGroup.secondCountableTopology_zeroGroup
  have : CompactSpace R.maximalCompact := isCompact_iff_compactSpace.mp R.isCompact_maximalCompact
  have : SecondCountableTopology R.maximalCompact := TopologicalSpace.Subtype.secondCountableTopology _
  have : SecondCountableTopology P.nilradicalSubgroup := TopologicalSpace.Subtype.secondCountableTopology _
  have : LocallyCompactSpace P.nilradicalSubgroup :=
    P.nilradicalExpHomeomorph.locallyCompactSpace_iff.mp inferInstance
  let Z := twistedCentralizer (MonoidHom.id R.zeroGroup) δ
  let F := fun q => ‖twistedOrbitFunction (MonoidHom.id R.zeroGroup) δ f q‖ₑ
  have hF : Continuous F := by
    apply (leftQuotient_isOpenQuotientMap Z).isQuotientMap.continuous_iff.mpr
    change Continuous fun x : R.zeroGroup => ‖f (x⁻¹ * δ * x)‖ₑ
    fun_prop
  let ψ := fun p : P.leviGroup.zeroGroup × (P.nilradicalSubgroup × R.maximalCompact) =>
    leftQuotientMap Z (P.leviZeroInclusion p.1 * P.nilradicalCompactMul p.2)
  have hψ : Continuous ψ := (leftQuotient_isOpenQuotientMap Z).continuous.comp
    ((P.continuous_leviZeroInclusion.comp continuous_fst).mul
      (P.continuous_nilradicalCompactMul.comp continuous_snd))
  rw [htr f, hcμ, lintegral_smul_measure, lintegral_map hF.measurable hψ.measurable,
    lintegral_prod (fun p => F (ψ p)) (hF.comp hψ).measurable.aemeasurable, smul_eq_mul]
  simp_rw [P.constantTerm_norm_conj μN hI δ t Y he' hδ f hf hfc hfs]
  rw [lintegral_const_mul' _ _ hb', mul_assoc c, ← mul_assoc b⁻¹,
    ENNReal.inv_mul_cancel hb hb', one_mul]
  rfl

end Langlands.RealReductive
