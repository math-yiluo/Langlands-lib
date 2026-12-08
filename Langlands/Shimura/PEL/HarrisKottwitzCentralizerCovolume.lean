import Langlands.Shimura.PEL.HarrisKottwitzCentralizerDensity
import Langlands.Shimura.PEL.HarrisKottwitzCentralizerFiniteTransport
import Langlands.Shimura.PEL.HarrisKottwitzCentralizerProductMeasure
import Langlands.Shimura.PEL.HarrisKottwitzGeometricConjugateTransporter
import Langlands.Shimura.Unitary.KottwitzSplitChartTangentHaar
import Langlands.Global.SimilitudeSliceDensityTransport

/-! # Covolumes in a fixed stable and finite adelic class -/

noncomputable section

open NumberField MeasureTheory MeasureTheory.Measure
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzGlobal

open Langlands.Algebra Langlands.BaseChange Langlands.CentralSimple Langlands.Global
open Langlands.QuotientIntegration Langlands.TraceFormula Langlands.Shimura.KottwitzReal
open Langlands.Shimura.AlgebraInvolution

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace finiteAdelicBorel

private local instance {B : Type} [Ring B] [Algebra ℚ B] (τ : AlgebraInvolution ℚ B) :
    BorelSpace τ.FiniteAdelicPoints := ⟨rfl⟩

private def pullRealFactor {A : Type} [Ring A] [Algebra ℚ A]
    (σ : AlgebraInvolution ℚ A) (γ : σ.similitudes)
    (μ : Measure (twistedCentralizer (MonoidHom.id (normOne σ))
      (normalized σ (σ.diagonalPoints ℝ γ)))) :
    Measure (σ.similitudeCentralizerInvolution γ).realSlice :=
  μ.map (centralizerSliceEquiv σ γ).symm

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [_root_.Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "s" => D.rationalInvolution
local notation "B" γ:max => (s).similitudeCentralizerAlgebra γ
local notation "t" γ:max => (s).similitudeCentralizerInvolution γ
local notation "Af" => FiniteAdeles ℚ
local notation "G₁" => normOne s
local notation "Gf" => (s).FiniteAdelicPoints
local notation "γr" γ:max => (s).diagonalPoints ℝ γ
local notation "γf" γ:max => (s).finiteAdelicDiagonal γ
local notation "g" γ:max => (s).underlyingUnit γ
local notation "C₁" γ:max =>
  twistedCentralizer (MonoidHom.id G₁) (normalized s (γr γ))
local notation "Cf" γ:max =>
  twistedCentralizer (MonoidHom.id Gf) (γf γ)

omit [IsScalarTower E F A] in
private theorem centralizerInvolution_secondKind (γ : (s).similitudes) :
    (t γ).IsSecondKind := by
  have h := cmConjugation_ne_one E F
  obtain ⟨a, ha⟩ : ∃ a : F, cmConjugation E F a ≠ a := by
    by_contra hn
    apply h
    ext b
    exact not_exists.mp hn b |> not_not.mp
  let z : B γ := ⟨algebraMap F A a,
    ((s).mem_similitudeCentralizerAlgebra_iff γ _).mpr (Algebra.commutes a _).symm⟩
  refine ⟨z, ?_, ?_⟩
  · rw [Subring.mem_center_iff]
    intro b
    exact Subtype.ext (Algebra.commutes a b.val).symm
  · intro hz
    have he : D.involution (algebraMap F A a) = algebraMap F A a := congrArg Subtype.val hz
    rw [D.onCenter] at he
    let : IsSimpleRing A := D.simple
    exact ha ((algebraMap F A).injective he)

variable [Module.Finite ℚ A]
variable [SecondCountableTopology (normOne D.rationalInvolution)]
  [SecondCountableTopology D.rationalInvolution.FiniteAdelicPoints]

omit [SecondCountableTopology (normOne D.rationalInvolution)]
  [SecondCountableTopology D.rationalInvolution.FiniteAdelicPoints] in
private theorem map_realFactor_eq_map_orbital (γ : (s).similitudes)
    {c : ℝ} (μ : Measure (normOne D.rationalInvolution)) (O : OrbitalMeasures D C μ (γr γ) c)
    (μ₁ : @Measure (C₁ γ) Subtype.instMeasurableSpace) (h : ∀ U, μ₁ U = O.centralizer U) :
    pullRealFactor s γ μ₁ = O.centralizer.map (centralizerSliceEquiv s γ).symm := by
  let e := (centralizerSliceEquiv s γ).symm
  ext S hS
  have h₁ : @Measurable (C₁ γ) (t γ).realSlice Subtype.instMeasurableSpace _ e := by
    let : MeasurableSpace (C₁ γ) := Subtype.instMeasurableSpace
    let : BorelSpace (C₁ γ) := Subtype.borelSpace _
    exact e.continuous.measurable
  have h₂ : @Measurable (C₁ γ) (t γ).realSlice (sliceCentralizerMeasurableSpace D (γr γ)) _ e := by
    let := sliceCentralizerMeasurableSpace D (γr γ)
    let := sliceCentralizerBorelSpace D (γr γ)
    exact e.continuous.measurable
  rw [pullRealFactor, Measure.map_apply h₁ hS, Measure.map_apply h₂ hS]
  exact h _

set_option maxHeartbeats 2000000 in
/-- Within a rational stable class and a fixed finite adelic conjugacy
class, the compatible centralizer quotient masses agree. The finite
centralizer measures are transported by conjugation and the real factors
have the same Harris orbital density. -/
theorem rationalCentralizerCovolume_eq_of_finiteConj
    (hcovol : UnitarySimilitudeInnerTwistCovolumeStatement)
    (horders : SimilitudeCongruenceVolumeOrderIndependenceStatement)
    (hD : D.IsDivision) (γ η : (s).similitudes)
    (hstable : IsStablyConjugate D (γr γ) (γr η))
    (x : Gf) (hx : twistedConj (MonoidHom.id Gf) x (γf γ) = γf η)
    {c : ℝ} (μ : Measure (normOne D.rationalInvolution))
    (O : OrbitalMeasures D C μ (D.rationalInvolution.diagonalPoints ℝ γ) c)
    (O' : OrbitalMeasures D C μ (D.rationalInvolution.diagonalPoints ℝ η) c)
    (μ₁ : @Measure (C₁ γ) Subtype.instMeasurableSpace)
    (μ₁' : @Measure (C₁ η) Subtype.instMeasurableSpace)
    (hμ₁ : ∀ U, μ₁ U = O.centralizer U) (hμ₁' : ∀ U, μ₁' U = O'.centralizer U)
    (μf : Measure (Cf γ)) [μf.IsHaarMeasure] [SFinite μf]
    (ν : Measure (LeftQuotient (rationalCentralizer s γ)))
    (ν' : Measure (LeftQuotient (rationalCentralizer s η)))
    (hν : IsCompatible (rationalCentralizer s γ) (realFiniteCentralizerMeasure (σ := s) γ μ₁ μf)
      Measure.count ν)
    (hν' : IsCompatible (rationalCentralizer s η) (realFiniteCentralizerMeasure (σ := s) η μ₁'
      (μf.map (centralizerConjOfEq x (γf γ) (γf η) hx))) Measure.count ν') :
    ν Set.univ = ν' Set.univ := by
  have hC : IsConj ((s).diagonalPoints ℂ γ) ((s).diagonalPoints ℂ η) := by
    unfold IsStablyConjugate at hstable
    simpa only [pointsMap_diagonalPoints] using hstable
  obtain ⟨d, hd, hc⟩ := D.exists_conj_commute_of_isConj_diagonalPoints hD ℂ hC
  let := D.divisionRingOfIsDivision hD
  let := (s).similitudeCentralizerDivisionRing γ
  let := (s).similitudeCentralizerDivisionRing η
  let t₁ := t γ
  let t₂ := t η
  let m := (s).centralizerGramUnit γ d hc
  have hm := (s).centralizerGramUnit_fixed γ d hc
  let t₃ := t₁.hermitianTwist m hm
  let p := (s).similitudeCentralizerConj γ η d hd
  have hp (v : B γ) : p (t₃ v) = t₂ (p v) := similitudeCentralizerConj_involution s γ η d hd hc v
  let pR := Algebra.TensorProduct.congr (AlgEquiv.refl : ℝ ≃ₐ[ℝ] ℝ) p
  let pF := Algebra.TensorProduct.congr (AlgEquiv.refl : Af ≃ₐ[Af] Af) p
  have hpR := baseChange_congr_involution t₃ t₂ p hp ℝ
  have hpF := baseChange_congr_involution t₃ t₂ p hp Af
  let u := ((s).baseChange Af).underlyingUnit (x⁻¹ : Gf)
  have hu := underlyingUnit_conj s γ η x hx
  have huσ (v : Af ⊗[ℚ] A) :
      unitConjugationAlgEquiv (F := Af) u ((s).baseChange Af v) =
        (s).baseChange Af (unitConjugationAlgEquiv (F := Af) u v) :=
    (KottwitzLocal.involution_conj (σ := D.toSecondKindInvolution) (x⁻¹ : Gf) v).symm
  let ef := (s).similitudeCentralizerTwistIntertwiner γ η Af d hd u hu
  have hef := similitudeCentralizerTwistIntertwiner_involution s γ η Af d hd hc u hu huσ
  have hdiag (v : Af ⊗[ℚ] B γ) :
      (s).similitudeCentralizerInclusion η Af (pF (ef.symm v)) =
        unitConjugationAlgEquiv (F := Af) u ((s).similitudeCentralizerInclusion γ Af v) := by
    let b := (s).similitudeCentralizerBaseChangeConj γ η Af u hu
    have h : pF (ef.symm v) = b v := pF.apply_symm_apply (b v)
    rw [h, similitudeCentralizerInclusion_baseChangeConj]
  obtain ⟨r, _, hrank, htrace⟩ := exists_regularTrace_mul_of_divisionSubalgebra (B γ).val
  obtain ⟨r', _, hrank', htrace'⟩ := exists_regularTrace_mul_of_divisionSubalgebra (B η).val
  have hrr : r = r' := by
    have hdim := p.toLinearEquiv.finrank_eq
    rw [← hdim, hrank] at hrank'
    exact Nat.eq_of_mul_eq_mul_left Module.finrank_pos hrank'
  subst r'
  have hskew : Module.finrank ℝ t₁.realSkew = Module.finrank ℝ t₂.realSkew :=
    (finrank_realSkew_eq_of_finiteAdelic_intertwiner t₃ t₁ ef hef).symm.trans
      (finrank_realSkew_eq_of_finiteAdelic_intertwiner t₃ t₂ pF hpF)
  let r₁ := centralizerSliceEquiv s γ
  let r₂ := centralizerSliceEquiv s η
  let f₁ : t₁.FiniteAdelicPoints ≃ₜ* Cf γ := (s).similitudeCentralizerPointsContinuousEquiv γ Af
  let f₂ : t₂.FiniteAdelicPoints ≃ₜ* Cf η := (s).similitudeCentralizerPointsContinuousEquiv η Af
  let efP := finiteAdelicSimilitudesEquiv t₁ t₃ ef hef
  let pFR := similitudePointsContinuousEquiv t₃ t₂ Af pF hpF
  let pRR := similitudeRealSliceEquiv t₃ t₂ pR hpR
  let cx := centralizerConjOfEq x (γf γ) (γf η) hx
  let μf' : Measure (Cf η) := μf.map cx
  let ρ₁ : Measure t₁.realSlice := pullRealFactor s γ μ₁
  let ρ₁' : Measure t₂.realSlice := pullRealFactor s η μ₁'
  let ρf : Measure t₁.FiniteAdelicPoints := μf.map f₁.symm
  let ρf' : Measure t₂.FiniteAdelicPoints := μf'.map f₂.symm
  have hρ₁ := map_realFactor_eq_map_orbital D C γ μ O μ₁ hμ₁
  have hρ₁' := map_realFactor_eq_map_orbital D C η μ O' μ₁' hμ₁'
  let a := c * Real.sqrt (((r : ℝ) / (2 * (n : ℝ))) ^ Module.finrank ℝ t₁.realSkew)
  have hden : t₁.HasSliceTraceDensity ρ₁ a := by
    change (t γ).HasSliceTraceDensity (pullRealFactor s γ μ₁) a
    rw [hρ₁]
    exact hasSliceTraceDensity_of_orbitalMeasures D C γ hD μ O r htrace
  have hden' : t₂.HasSliceTraceDensity ρ₁' a := by
    change (t η).HasSliceTraceDensity (pullRealFactor s η μ₁') a
    rw [hρ₁']
    have h := hasSliceTraceDensity_of_orbitalMeasures D C η hD μ O' r htrace'
    change t₂.HasSliceTraceDensity (O'.centralizer.map r₂.symm)
      (c * Real.sqrt (((r : ℝ) / (2 * (n : ℝ))) ^ Module.finrank ℝ t₂.realSkew)) at h
    rw [← hskew] at h
    exact h
  have hden₃ : t₃.HasSliceTraceDensity (ρ₁'.map pRR.symm) a :=
    HasSliceTraceDensity.map_of_algEquiv t₂ t₃ pR.symm
      (equiv_symm_involution (t₃.baseChange ℝ) (t₂.baseChange ℝ) pR hpR) hden'
  have commutesPoint (v : t₁.FiniteAdelicPoints) :
      f₂ (pFR (efP.symm v)) = cx (f₁ v) :=
    finiteCentralizerConj_twist_diagram s γ η x hx t₃ pF hpF ef hef hdiag v
  have hρf₃ : ρf'.map pFR.symm = ρf.map efP.symm := by
    have hcx : Measurable (cx : Cf γ → Cf η) := cx.continuous.measurable
    have hf₁ : Measurable (f₁.symm : Cf γ → t₁.FiniteAdelicPoints) := f₁.symm.continuous.measurable
    have hf₂ : Measurable (f₂.symm : Cf η → t₂.FiniteAdelicPoints) := f₂.symm.continuous.measurable
    have hpFR : Measurable (pFR.symm : t₂.FiniteAdelicPoints → t₃.FiniteAdelicPoints) :=
      pFR.symm.continuous.measurable
    have hefP : Measurable (efP.symm : t₁.FiniteAdelicPoints → t₃.FiniteAdelicPoints) :=
      efP.symm.continuous.measurable
    change (((μf.map cx).map f₂.symm).map pFR.symm) = (μf.map f₁.symm).map efP.symm
    rw [Measure.map_map hf₂ hcx, Measure.map_map hpFR (hf₂.comp hcx), Measure.map_map hefP hf₁]
    congr 1
    funext y
    have q := congrArg (fun w : Cf η => pFR.symm (f₂.symm w)) (commutesPoint (f₁.symm y))
    simpa only [Function.comp_apply, ContinuousMulEquiv.symm_apply_apply,
      ContinuousMulEquiv.apply_symm_apply] using q.symm
  let : SecondCountableTopology (Cf γ) := TopologicalSpace.Subtype.secondCountableTopology (Cf γ : Set Gf)
  let : SecondCountableTopology (Cf η) := TopologicalSpace.Subtype.secondCountableTopology (Cf η : Set Gf)
  let : SecondCountableTopology t₁.FiniteAdelicPoints := f₁.toHomeomorph.isEmbedding.secondCountableTopology
  let : SecondCountableTopology t₂.FiniteAdelicPoints := f₂.toHomeomorph.isEmbedding.secondCountableTopology
  let : SecondCountableTopology t₃.FiniteAdelicPoints := pFR.toHomeomorph.isEmbedding.secondCountableTopology
  let : SecondCountableTopology t₁.realSlice := secondCountableTopology_normOne t₁
  let : SecondCountableTopology t₃.realSlice := secondCountableTopology_normOne t₃
  let : ρ₁.IsHaarMeasure := by
    change (pullRealFactor s γ μ₁).IsHaarMeasure
    rw [hρ₁]
    let : O.centralizer.IsHaarMeasure := O.haar
    exact r₁.symm.isHaarMeasure_map O.centralizer
  let : ρ₁'.IsHaarMeasure := by
    change (pullRealFactor s η μ₁').IsHaarMeasure
    rw [hρ₁']
    let : O'.centralizer.IsHaarMeasure := O'.haar
    exact r₂.symm.isHaarMeasure_map O'.centralizer
  let : μf'.IsHaarMeasure := cx.isHaarMeasure_map μf
  let : ρf.IsHaarMeasure := f₁.symm.isHaarMeasure_map μf
  let : ρf'.IsHaarMeasure := f₂.symm.isHaarMeasure_map μf'
  let : (ρ₁'.map pRR.symm).IsHaarMeasure := pRR.symm.isHaarMeasure_map ρ₁'
  let : (ρf'.map pFR.symm).IsHaarMeasure := pFR.symm.isHaarMeasure_map ρf'
  let M₁ := sliceProductMeasure t₁ ρ₁ ρf
  let M₂ := sliceProductMeasure t₂ ρ₁' ρf'
  let M₃ := sliceProductMeasure t₃ (ρ₁'.map pRR.symm) (ρf'.map pFR.symm)
  have hcompat : AreTraceCompatible t₁ t₃ M₁ M₃ :=
    AreTraceCompatible.of_finiteAdelic_transport horders t₁ t₃ ef hef
      (isSliceProductHaar_sliceProductMeasure t₁ ρ₁ ρf)
      (isSliceProductHaar_sliceProductMeasure t₃ _ _) hden hden₃ hρf₃
  obtain ⟨ν₁, hν₁, hmass₁⟩ := exists_isCompatible_sliceProductMeasure s γ μ₁ μf ν hν
  obtain ⟨ν₂, hν₂, hmass₂⟩ := exists_isCompatible_sliceProductMeasure s η μ₁' μf' ν' hν'
  let q := similitudeAdelicSliceEquiv t₃ t₂ p hp
  have hq : t₂.rationalSliceSubgroup.map q.symm.toMonoidHom = t₃.rationalSliceSubgroup := by
    rw [← similitudeAdelicSliceEquiv_map_rational t₃ t₂ p hp, Subgroup.map_map]
    rw [show q.symm.toMonoidHom.comp q.toMonoidHom = MonoidHom.id t₃.SlicePoints from
      MonoidHom.ext q.symm_apply_apply, Subgroup.map_id]
  have hqM : M₂.map q.symm = M₃ :=
    sliceProductMeasure_map t₂ t₃ ρ₁' ρf' q.symm pRR.symm pFR.symm (fun _ => rfl)
  let ν₃ := ν₂.map (LeftCosetSpace.congrHomeomorph t₂.rationalSliceSubgroup t₃.rationalSliceSubgroup
    q.symm hq)
  have hν₂' : IsCompatible t₂.rationalSliceSubgroup M₂ Measure.count ν₂ := hν₂
  have hν₃ : IsCompatible t₃.rationalSliceSubgroup M₃ Measure.count ν₃ := by
    simpa only [hqM] using isCompatible_map_count q.symm hq M₂ ν₂ hν₂'
  have hmass₃ : ν₃ Set.univ = ν₂ Set.univ := by
    exact Measure.map_apply_of_aemeasurable
      (LeftCosetSpace.congrHomeomorph t₂.rationalSliceSubgroup t₃.rationalSliceSubgroup
        q.symm hq).continuous.measurable.aemeasurable MeasurableSet.univ
  exact hmass₁.symm.trans ((hcovol (B γ) t₁ (centralizerInvolution_secondKind D γ)
    m hm M₁ M₃ ν₁ ν₃ hcompat hν₁ hν₃).trans (hmass₃.trans hmass₂))

end Langlands.Shimura.KottwitzGlobal
