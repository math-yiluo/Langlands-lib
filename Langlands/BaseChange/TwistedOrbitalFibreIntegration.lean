import Langlands.BaseChange.RegularCyclicTwistedOrbit
import Langlands.BaseChange.TwoBlockTwistedOrbitalDescentStatement
import Langlands.BaseChange.TwistedLocalDescent.ConstantTerm
import Langlands.BaseChange.TwistedOrbitalIwasawa

/-! # Integration along the radical of an Iwasawa decomposition -/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory MeasureTheory.Measure GeneralLinear HarmonicAnalysis
open JacquetLanglands QuotientIntegration TraceFormula TwistedVanDijk _root_.Topology
open scoped ENNReal NNReal

universe u v

variable {F : Type u} [Field F] [TopologicalSpace F]
  {E : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [IsModuleTopology F E] (σ : E ≃ₐ[F] E) {n : ℕ} (B : BlockShape n)

attribute [local instance] LocalFieldTopology.t2Space
  LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology
  unipotentSubgroup_secondCountable unipotentSubgroup_locallyCompact
  integralGL_compactSpace integralGL_secondCountable
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

local notation "G" => GeneralLinear n E
local notation "M" => B.Levi E
local notation "U" => B.unipotentSubgroup E
local notation "K" => integralGL E n

/-- The radical coordinate of the twisted conjugate of a Levi point by a radical point. -/
def twistedRadicalFibre (x : M) (y : U) : U :=
  let e := B.unipotentAmbientEquivContinuous E
  (e (B.leviAction E x⁻¹ (e.symm y)))⁻¹ * unipotentContinuousAut σ B y

theorem continuous_twistedRadicalFibre (x : M) :
    Continuous (twistedRadicalFibre σ B x) := by
  let e := B.unipotentAmbientEquivContinuous E
  exact (e.continuous.comp ((B.continuous_leviAction E).comp
    (continuous_const.prodMk e.symm.continuous))).inv.mul
    (unipotentContinuousAut σ B).continuous

@[simp]
theorem coe_twistedRadicalFibre (x : M) (y : U) :
    (twistedRadicalFibre σ B x y : G) =
      (B.leviEmbedding E x)⁻¹ * (y : G)⁻¹ * B.leviEmbedding E x *
        entrywiseAut σ n (y : G) := by
  let e := B.unipotentAmbientEquivContinuous E
  have hy : (B.unipotentAmbientEquiv E (e.symm y) : G) = y.val :=
    congrArg Subtype.val (e.apply_symm_apply y)
  change (B.unipotentAmbientEquiv E (B.leviAction E x⁻¹ (e.symm y)) : G)⁻¹ *
    entrywiseAut σ n (y : G) = _
  rw [BlockShape.unipotentAmbientEquiv_leviAction, hy, map_inv]
  group

variable [MeasurableSpace (GeneralLinear n E)] [BorelSpace (GeneralLinear n E)]

/-- Haar measure on the ambient radical with its intersection with the maximal compact
subgroup of volume one. -/
def orbitalDescentRadicalHaar : Measure U :=
  (standardRadicalHaar E B).map (B.unipotentAmbientEquivContinuous E)

instance orbitalDescentRadicalHaar_isHaarMeasure :
    (orbitalDescentRadicalHaar (E := E) B).IsHaarMeasure :=
  (B.unipotentAmbientEquivContinuous E).isHaarMeasure_map _

theorem orbitalDescentRadicalHaar_integral :
    orbitalDescentRadicalHaar (E := E) B {y | (y : G) ∈ K} = 1 := by
  let e := B.unipotentAmbientEquivContinuous E
  change ((standardRadicalHaar E B).map e.toHomeomorph)
    ((Subtype.val : U → G) ⁻¹' (K : Set G)) = 1
  rw [Measure.map_apply e.continuous.measurable
    (((isOpen_integralGL (E := E) n).preimage continuous_subtype_val).measurableSet)]
  exact standardRadicalHaar_radicalCompact E B

set_option maxHeartbeats 1000000 in
/-- A pushforward formula for the radical fibres implies twisted orbital descent. The
fibre scalar is the product of the common descent factor and the half-modulus of the
Levi point. -/
theorem sigmaOrbitalIntegral_eq_constantTerm_of_radicalPushforward
    [MeasurableSpace M] [BorelSpace M]
    {l : ℕ} (hE : IsCyclicAlgebra σ l) (d : M)
    (hd : IsRegularSemisimple (cyclicNorm σ l (B.leviEmbedding E d)))
    (hC : sigmaCentralizer σ n (B.leviEmbedding E d) ≤ B.leviSubgroup E)
    (μG : Measure G) [μG.IsHaarMeasure]
    (μH : Measure (sigmaCentralizer σ n (B.leviEmbedding E d)))
    [μH.IsHaarMeasure] [μH.IsMulRightInvariant]
    (νG : Measure (LeftQuotient (sigmaCentralizer σ n (B.leviEmbedding E d))))
    (hνG : IsCompatible _ μG μH νG)
    (νM : Measure (LeftQuotient (twistedCentralizer (leviAut σ B) d)))
    (hνM : let e := twistedLeviCentralizerEquiv σ B d hC
      let μA := μH.map e.symm
      letI : μA.IsMulRightInvariant := isMulRightInvariant_map e.symm μH
      IsCompatible _ (orbitalDescentLeviHaar E B) μA νM)
    (c : ℝ≥0)
    (hpush : ∀ a : M, let x := twistedConj (leviAut σ B) a d
      (orbitalDescentRadicalHaar (E := E) B).map (twistedRadicalFibre σ B x) =
        (c * NNReal.sqrt ((LocalFieldData.ofInstances E).leviModulus B x : ℝ≥0)) •
          orbitalDescentRadicalHaar (E := E) B)
    (φ : SchwartzBruhat G) :
    sigmaOrbitalIntegral σ n (B.leviEmbedding E d) νG ⇑φ =
      (μG.real K : ℂ) * (c : ℂ) *
        twistedOrbitalIntegral (leviAut σ B) d νM
          ⇑(normalizedTwistedParabolicConstantTerm E B σ φ) := by
  let θ := entrywiseAut σ n
  let τ := leviAut σ B
  let H := sigmaCentralizer σ n (B.leviEmbedding E d)
  let A := twistedCentralizer τ d
  let e := twistedLeviCentralizerEquiv σ B d hC
  let μA := μH.map e.symm
  let : μA.IsMulRightInvariant := isMulRightInvariant_map e.symm μH
  let : μA.IsHaarMeasure := e.symm.isHaarMeasure_map μH
  let : νG.Regular := hνG.regular
  let : νM.Regular := hνM.regular
  have hH : IsClosed (H : Set G) :=
    isClosed_twistedCentralizer θ (continuous_entrywiseAut σ n) _
  have hA : IsClosed (A : Set M) :=
    isClosed_twistedCentralizer τ (leviContinuousAut σ B).continuous d
  let : LocallyCompactSpace (LeftQuotient H) := leftQuotient_locallyCompactSpace H
  let : LocallyCompactSpace (LeftQuotient A) := leftQuotient_locallyCompactSpace A
  let : SecondCountableTopology (LeftQuotient A) :=
    (leftQuotient_isOpenQuotientMap A).secondCountableTopology
  have hmap : μA.map e = μH := by
    change (μH.map e.symm.toHomeomorph).map e.toHomeomorph = μH
    have hcomp : (e.toHomeomorph : A → H) ∘ e.symm.toHomeomorph = id :=
      funext e.apply_symm_apply
    rw [Measure.map_map e.continuous.measurable e.symm.continuous.measurable,
      hcomp, Measure.map_id]
  let μU := orbitalDescentRadicalHaar (E := E) B
  let μK := standardCompactHaar E n
  let μUK := μU.prod μK
  let μ := νM.prod μUK
  let t (p : U × K) : G := (p.1 : G) * (p.2 : G)
  have he (a : A) : (e a).val = B.leviEmbedding E a.val := rfl
  let qmap := quotientProductMap A H (B.leviEmbeddingContinuous E) t
    (fun a => he a ▸ (e a).property)
  have hqc : Continuous qmap :=
    continuous_quotientProductMap A H (B.leviEmbeddingContinuous E) t
      ((continuous_subtype_val.comp continuous_fst).mul
        (continuous_subtype_val.comp continuous_snd)) _
  have hν : νG = (μG K).toNNReal • μ.map qmap :=
    quotientMeasure_eq_smul_iwasawa B A H hA hH e he μG (orbitalDescentLeviHaar E B)
      μU μK (orbitalDescentLeviHaar_integral E B) (orbitalDescentRadicalHaar_integral B)
      μA μH hmap νM νG hνM hνG
  let f := twistedOrbitFunction θ (B.leviEmbedding E d) ⇑φ
  obtain ⟨hfc, hf₀⟩ := continuous_hasCompactSupport_cyclicTwistedOrbitFunction hE
    (B.leviEmbedding E d) ⇑φ hd φ.continuous φ.hasCompactSupport
  have hf : Integrable f νG := hfc.integrable_of_hasCompactSupport hf₀
  have hK₀ : μG K ≠ 0 := (isOpen_integralGL (E := E) n).measure_ne_zero μG
    ⟨1, (integralGL E n).one_mem⟩
  have hKtop : μG K ≠ ⊤ := (isCompact_integralGL (E := E) n).measure_lt_top.ne
  have hν' : νG = μG K • μ.map qmap := by
    rw [hν, ← coe_nnreal_smul, ENNReal.coe_toNNReal hKtop]
  rw [hν'] at hf
  have hfmap := (integrable_smul_measure hK₀ hKtop).mp hf
  let g := f ∘ qmap
  have hg : Integrable g μ := hfmap.comp_measurable hqc.measurable
  have hslice (a : M) (y : U) (κ : K) :
      g (leftQuotientMap A a, y, κ) = φ ((κ : G)⁻¹ *
        B.leviEmbedding E (twistedConj τ a d) *
        (twistedRadicalFibre σ B (twistedConj τ a d) y : G) * θ (κ : G)) := by
    change φ ((B.leviEmbedding E a * ((y : G) * (κ : G)))⁻¹ *
      B.leviEmbedding E d * θ (B.leviEmbedding E a * ((y : G) * (κ : G)))) = _
    have hx : B.leviEmbedding E (twistedConj τ a d) =
        (B.leviEmbedding E a)⁻¹ * B.leviEmbedding E d * θ (B.leviEmbedding E a) := by
      rw [twistedConj, map_mul, map_mul, map_inv, entrywiseAut_leviEmbedding]
    rw [coe_twistedRadicalFibre, hx, map_mul, map_mul, mul_inv_rev, mul_inv_rev]
    dsimp only [θ]
    group
  have hfibre (q : LeftQuotient A) (hq : Integrable (fun p => g (q, p)) μUK) :
      (∫ p, g (q, p) ∂μUK) = (c : ℂ) *
        twistedOrbitFunction τ d ⇑(normalizedTwistedParabolicConstantTerm E B σ φ) q := by
    induction q using Quotient.inductionOn with
    | h a =>
      let x := twistedConj τ a d
      let I (y : U) := ∫ κ : K, φ ((κ : G)⁻¹ * B.leviEmbedding E x *
        (y : G) * θ (κ : G)) ∂μK
      have hI : StronglyMeasurable I := by
        apply StronglyMeasurable.integral_prod_right
        exact (φ.continuous.comp
          ((((continuous_subtype_val.comp continuous_snd).inv.mul continuous_const).mul
            (continuous_subtype_val.comp continuous_fst)).mul
            ((continuous_entrywiseAut σ n).comp
              (continuous_subtype_val.comp continuous_snd)))).stronglyMeasurable
      have hterm :=
        TwistedLocalDescent.normalizedTwistedParabolicConstantTerm_apply_unipotentSubgroup
          σ B μU (orbitalDescentRadicalHaar_integral B) μK φ x
      calc
        (∫ p, g (Quotient.mk _ a, p) ∂μUK) =
            ∫ y, I (twistedRadicalFibre σ B x y) ∂μU := by
          rw [integral_prod _ hq]
          exact integral_congr_ae (Filter.Eventually.of_forall fun y =>
            integral_congr_ae (Filter.Eventually.of_forall (hslice a y)))
        _ = ∫ y, I y ∂(μU.map (twistedRadicalFibre σ B x)) :=
          (integral_map (continuous_twistedRadicalFibre σ B x).measurable.aemeasurable
            hI.aestronglyMeasurable).symm
        _ = (c : ℂ) *
            twistedOrbitFunction τ d ⇑(normalizedTwistedParabolicConstantTerm E B σ φ)
              (Quotient.mk _ a) := by
          rw [hpush a, ← coe_nnreal_smul, integral_smul_measure, twistedOrbitFunction_mk]
          change _ = (c : ℂ) * normalizedTwistedParabolicConstantTerm E B σ φ x
          rw [hterm, LocalFieldData.leviHalfModulus_apply, ENNReal.coe_toReal, Complex.real_smul]
          push_cast
          exact mul_assoc _ _ _
  change (∫ q, f q ∂νG) = _
  rw [hν', integral_smul_measure, integral_map hqc.measurable.aemeasurable hfc.aestronglyMeasurable]
  change (μG K).toReal • (∫ p, g p ∂μ) = _
  rw [integral_prod _ hg,
    integral_congr_ae (hg.prod_right_ae.mono fun q hq => hfibre q hq), integral_const_mul,
    Complex.real_smul, ← mul_assoc]
  rfl

end Langlands.BaseChange
