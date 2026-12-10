import Langlands.Analysis.Local.QuotientCompatibleScaling
import Langlands.Shimura.PEL.HarrisKottwitzCentralizerDensity
import Langlands.Shimura.PEL.HarrisKottwitzRegularCentralizerMeasures
import Langlands.Shimura.PEL.HarrisKottwitzRegularRealCentralizer
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzRegularCentralizerTransport
import Langlands.Global.SimilitudeRealSliceHaar
import Langlands.Global.SimilitudeSliceDensityTransport

/-! # Counting covolumes of regular Harris centralizers -/

noncomputable section

open NumberField MeasureTheory
open Langlands.Algebra Langlands.BaseChange Langlands.CentralSimple Langlands.Global
open Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.Shimura.AlgebraInvolution Langlands.Shimura.KottwitzReal
open Langlands.Shimura.PEL.KottwitzPointCount
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.KottwitzGlobal

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace finiteAdelicBorel

private local instance {B : Type} [Ring B] [Algebra ℚ B] (τ : AlgebraInvolution ℚ B) :
    BorelSpace τ.FiniteAdelicPoints := ⟨rfl⟩

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A]
  [Algebra E A] [Algebra K A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
  {Φ : (E →+* ℝ) → (K →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "τ" γ:max => (σ).similitudeCentralizerInvolution γ
local notation "B" γ:max => (σ).similitudeCentralizerAlgebra γ
local notation "Af" => FiniteAdeles ℚ
local notation "G₁" => normOne σ
local notation "Gf" => (σ).FiniteAdelicPoints
local notation "γr" γ:max => (σ).diagonalPoints ℝ γ
local notation "γf" γ:max => (σ).finiteAdelicDiagonal γ
local notation "C₁" γ:max => twistedCentralizer (MonoidHom.id G₁) (normalized σ (γr γ))
local notation "Cf" γ:max => twistedCentralizer (MonoidHom.id Gf) (γf γ)

include C

private def orbitalSliceMeasure (γ : (σ).similitudes)
    {c : ℝ} (μ : Measure G₁) (O : OrbitalMeasures D C μ (γr γ) c) :
    Measure (τ γ).realSlice :=
  O.centralizer.map (centralizerSliceEquiv σ γ).symm

attribute [-instance] sliceCentralizerMeasurableSpace sliceCentralizerBorelSpace

/-- In the regular elliptic case the counting covolume factors into the
real slice mass and the finite counting covolume. -/
theorem regularCentralizerCovolume_factor
    (γ : (σ).similitudes) (hr : IsRegularRational D γ)
    (he : PEL.KottwitzPointCount.IsElliptic D γ) :
    letI : MeasurableSpace (C₁ γ) := Subtype.instMeasurableSpace
    ∀ (μ₁ : Measure (C₁ γ)) [μ₁.IsHaarMeasure]
    (μf : Measure (Cf γ)) [μf.IsHaarMeasure]
    (ν : Measure (LeftQuotient (rationalCentralizer σ γ)))
    (Q : FiniteCentralizerQuotient (τ γ)
      (μf.map ((σ).similitudeCentralizerPointsContinuousEquiv γ Af).symm)),
    IsCompatible (rationalCentralizer σ γ)
      (realFiniteCentralizerMeasure γ μ₁ μf) Measure.count ν →
    ν Set.univ = μ₁ Set.univ * Q.measure Set.univ := by
  intro μ₁ _ μf _ ν Q hν
  let : IsSimpleRing A := D.simple
  let : LocallyCompactSpace Af := finiteAdeles_locallyCompactSpace ℚ
  let : T2Space Af := Shimura.t2Space_finiteAdeles ℚ
  let : T2Space Gf := (σ).points_t2Space Af
  let : LocallyCompactSpace Gf := (σ).points_locallyCompactSpace Af
  let : SecondCountableTopology Af := finiteAdeles_secondCountableTopology ℚ
  let : SecondCountableTopology Gf := KottwitzLocal.points_secondCountableTopology σ Af
  let : LocallyCompactSpace (Cf γ) := (isClosed_twistedCentralizer_id (γf γ)).locallyCompactSpace
  let : SecondCountableTopology (Cf γ) := TopologicalSpace.Subtype.secondCountableTopology _
  let r := centralizerSliceEquiv σ γ
  let f : (τ γ).FiniteAdelicPoints ≃ₜ* Cf γ :=
    (σ).similitudeCentralizerPointsContinuousEquiv γ Af
  let : SecondCountableTopology (τ γ).FiniteAdelicPoints :=
    f.toHomeomorph.isEmbedding.secondCountableTopology
  let : (μ₁.map r.symm).IsHaarMeasure := r.symm.isHaarMeasure_map μ₁
  let : (μf.map f.symm).IsHaarMeasure := f.symm.isHaarMeasure_map μf
  let : CompactSpace (τ γ).realSlice := compactSpace_realSlice_of_isRegularElliptic D C γ hr he
  obtain ⟨ν', hν', hmass⟩ := exists_isCompatible_sliceProductMeasure σ γ μ₁ μf ν hν
  rw [← hmass, sliceCovolumeFactorization (τ γ) (μ₁.map r.symm) (μf.map f.symm) ν' Q hν']
  have hrm : Measurable (r.symm : C₁ γ → (τ γ).realSlice) := r.symm.continuous.measurable
  rw [Measure.map_apply hrm MeasurableSet.univ, Set.preimage_univ]

omit [IsScalarTower ℚ K A] in
private theorem map_realMeasure_eq_map_orbital (γ : (σ).similitudes)
    {c : ℝ} (μ : Measure G₁) (O : OrbitalMeasures D C μ (γr γ) c)
    (μ₁ : Measure (C₁ γ)) (h : ∀ U, μ₁ U = O.centralizer U) :
    μ₁.map (centralizerSliceEquiv σ γ).symm = orbitalSliceMeasure D C γ μ O := by
  let r := (centralizerSliceEquiv σ γ).symm
  ext S hS
  have hr : Measurable (r : C₁ γ → (τ γ).realSlice) := r.continuous.measurable
  have hr' : @Measurable (C₁ γ) (τ γ).realSlice (sliceCentralizerMeasurableSpace D (γr γ)) _ r := by
    let := sliceCentralizerMeasurableSpace D (γr γ)
    let := sliceCentralizerBorelSpace D (γr γ)
    exact r.continuous.measurable
  rw [orbitalSliceMeasure, Measure.map_apply hr hS, Measure.map_apply hr' hS]
  exact h _

omit C [IsScalarTower E K A] [IsScalarTower ℚ K A] in
private theorem regularTransport_centralizerConj (hdiv : D.IsDivision) {γ η : (σ).similitudes}
    (hγ : IsRegularRational D γ) (e : RegularCentralizerTransport D γ η)
    (x : Gf) (hx : twistedConj (MonoidHom.id Gf) x (γf γ) = γf η)
    (z : (τ γ).FiniteAdelicPoints) :
    let fγ : (τ γ).FiniteAdelicPoints ≃ₜ* Cf γ := (σ).similitudeCentralizerPointsContinuousEquiv γ Af
    let fη : (τ η).FiniteAdelicPoints ≃ₜ* Cf η := (σ).similitudeCentralizerPointsContinuousEquiv η Af
    fη (e.pointsContinuousEquiv Af z) = centralizerConjOfEq x (γf γ) (γf η) hx (fγ z) := by
  dsimp only
  let fγ : (τ γ).FiniteAdelicPoints ≃ₜ* Cf γ := (σ).similitudeCentralizerPointsContinuousEquiv γ Af
  let fη : (τ η).FiniteAdelicPoints ≃ₜ* Cf η := (σ).similitudeCentralizerPointsContinuousEquiv η Af
  rw [show (σ).similitudeCentralizerPointsContinuousEquiv η Af =
    fη from rfl, show (σ).similitudeCentralizerPointsContinuousEquiv γ Af = fγ from rfl]
  apply Subtype.ext
  rw [centralizerConjOfEq_val]
  apply Subtype.ext
  apply Prod.ext
  · let u : Gf →* (Af ⊗[ℚ] A)ˣ := ((σ).baseChange Af).underlyingUnit
    have h := e.pointsContinuousEquiv_unit_eq_conj Af hdiv hγ (u x⁻¹)
      (underlyingUnit_conj σ γ η x hx) z
    change u (fη (e.pointsContinuousEquiv Af z)).val = u x⁻¹ * u (fγ z).val * (u x⁻¹)⁻¹ at h
    change u (fη (e.pointsContinuousEquiv Af z)).val = u (x⁻¹ * (fγ z).val * x)
    simpa only [_root_.map_mul, _root_.map_inv, inv_inv] using h
  · change Points.multiplier σ Af (fη (e.pointsContinuousEquiv Af z)).val =
      Points.multiplier σ Af (x⁻¹ * (fγ z).val * x)
    calc
      _ = Points.multiplier (τ η) Af (e.pointsContinuousEquiv Af z) :=
        similitudeCentralizerPointsEquiv_multiplier σ η Af _
      _ = Points.multiplier (τ γ) Af z :=
        similitudePointsContinuousEquiv_multiplier _ _ Af _ _ z
      _ = Points.multiplier σ Af (fγ z).val :=
        (similitudeCentralizerPointsEquiv_multiplier σ γ Af z).symm
      _ = _ := by
        rw [_root_.map_mul, _root_.map_mul, _root_.map_inv]
        let a := Points.multiplier σ Af x
        let b := Points.multiplier σ Af (fγ z).val
        change b = a⁻¹ * b * a
        rw [mul_comm a⁻¹ b, mul_assoc, inv_mul_cancel, mul_one]

set_option maxHeartbeats 2000000 in
omit [IsScalarTower ℚ K A] in
/-- The counting covolume is preserved in a regular stable class at a fixed
finite adelic conjugacy class with the transported finite Haar measure. -/
theorem regularCentralizerCovolume_eq (hdiv : D.IsDivision)
    (γ η : (σ).similitudes) (hγ : IsRegularRational D γ)
    (hstable : KottwitzReal.IsStablyConjugate D (γr γ) (γr η))
    (x : Gf) (hx : twistedConj (MonoidHom.id Gf) x (γf γ) = γf η)
    {c : ℝ} (μ : Measure G₁)
    (O : OrbitalMeasures D C μ (γr γ) c) (O' : OrbitalMeasures D C μ (γr η) c)
    (μ₁ : Measure (C₁ γ)) (μ₁' : Measure (C₁ η))
    (hμ₁ : ∀ U, μ₁ U = O.centralizer U) (hμ₁' : ∀ U, μ₁' U = O'.centralizer U)
    (μf : Measure (Cf γ)) [μf.IsHaarMeasure] [SFinite μf]
    (ν : Measure (LeftQuotient (rationalCentralizer σ γ)))
    (ν' : Measure (LeftQuotient (rationalCentralizer σ η)))
    (hν : IsCompatible (rationalCentralizer σ γ)
      (realFiniteCentralizerMeasure γ μ₁ μf) Measure.count ν)
    (hν' : IsCompatible (rationalCentralizer σ η) (realFiniteCentralizerMeasure η μ₁'
      (μf.map (centralizerConjOfEq x (γf γ) (γf η) hx))) Measure.count ν') :
    ν Set.univ = ν' Set.univ := by
  have hC : IsConj ((σ).diagonalPoints ℂ γ) ((σ).diagonalPoints ℂ η) := by
    unfold KottwitzReal.IsStablyConjugate at hstable
    simpa only [pointsMap_diagonalPoints] using hstable
  obtain ⟨d, hd, hc⟩ := D.exists_conj_commute_of_isConj_diagonalPoints hdiv ℂ hC
  let e : RegularCentralizerTransport D γ η := ⟨d, hd, fun b => by
    let m := (σ).centralizerGramUnit γ d hc
    have hm := (σ).centralizerGramUnit_fixed γ d hc
    have ht : (τ γ).hermitianTwist m hm b = (τ γ) b := by
      change (↑m⁻¹ : B γ) * (τ γ) b * (m : B γ) = _
      rw [mul_assoc, regularCentralizer_mul_comm D hdiv hγ ((τ γ) b) (m : B γ), ← mul_assoc,
        Units.inv_mul, one_mul]
    have h := similitudeCentralizerConj_involution σ γ η d hd hc b
    change (σ).similitudeCentralizerConj γ η d hd ((τ γ).hermitianTwist m hm b) = _ at h
    exact ht ▸ h⟩
  let := D.divisionRingOfIsDivision hdiv
  let := (σ).similitudeCentralizerDivisionRing γ
  let := (σ).similitudeCentralizerDivisionRing η
  let a := (σ).similitudeCentralizerConj γ η e.conjugator e.conjugates
  let aR := Algebra.TensorProduct.congr (AlgEquiv.refl : ℝ ≃ₐ[ℝ] ℝ) a
  let aF := Algebra.TensorProduct.congr (AlgEquiv.refl : Af ≃ₐ[Af] Af) a
  have haR := baseChange_congr_involution (τ γ) (τ η) a e.intertwines ℝ
  have haF := baseChange_congr_involution (τ γ) (τ η) a e.intertwines Af
  let r := similitudeRealSliceEquiv (τ γ) (τ η) aR haR
  let f := e.pointsContinuousEquiv Af
  let rγ := centralizerSliceEquiv σ γ
  let rη := centralizerSliceEquiv σ η
  let fγ : (τ γ).FiniteAdelicPoints ≃ₜ* Cf γ := (σ).similitudeCentralizerPointsContinuousEquiv γ Af
  let fη : (τ η).FiniteAdelicPoints ≃ₜ* Cf η := (σ).similitudeCentralizerPointsContinuousEquiv η Af
  let cx := centralizerConjOfEq x (γf γ) (γf η) hx
  let μf' : Measure (Cf η) := μf.map cx
  let ρf : Measure (τ γ).FiniteAdelicPoints := μf.map fγ.symm
  let ρf' : Measure (τ η).FiniteAdelicPoints := μf'.map fη.symm
  let ρ₁ : Measure (τ γ).realSlice := μ₁.map rγ.symm
  let ρ₁' : Measure (τ η).realSlice := μ₁'.map rη.symm
  have hρ₁ := map_realMeasure_eq_map_orbital D C γ μ O μ₁ hμ₁
  have hρ₁' := map_realMeasure_eq_map_orbital D C η μ O' μ₁' hμ₁'
  obtain ⟨m, _, hrank, htrace⟩ := exists_regularTrace_mul_of_divisionSubalgebra (B γ).val
  obtain ⟨m', _, hrank', htrace'⟩ := exists_regularTrace_mul_of_divisionSubalgebra (B η).val
  have hmm : m = m' := by
    have hdim := a.toLinearEquiv.finrank_eq
    rw [← hdim, hrank] at hrank'
    exact Nat.eq_of_mul_eq_mul_left Module.finrank_pos hrank'
  subst m'
  have hskew : Module.finrank ℝ (τ γ).realSkew = Module.finrank ℝ (τ η).realSkew :=
    finrank_realSkew_eq_of_finiteAdelic_intertwiner (τ γ) (τ η) aF haF
  let b := c * Real.sqrt (((m : ℝ) / (2 * (n : ℝ))) ^ Module.finrank ℝ (τ γ).realSkew)
  have hden : (τ γ).HasSliceTraceDensity ρ₁ b := by
    change (τ γ).HasSliceTraceDensity (μ₁.map rγ.symm) b
    rw [hρ₁]
    exact hasSliceTraceDensity_of_orbitalMeasures D C γ hdiv μ O m htrace
  have hden' : (τ η).HasSliceTraceDensity ρ₁' b := by
    change (τ η).HasSliceTraceDensity (μ₁'.map rη.symm) b
    rw [hρ₁']
    have h := hasSliceTraceDensity_of_orbitalMeasures D C η hdiv μ O' m htrace'
    change (τ η).HasSliceTraceDensity (orbitalSliceMeasure D C η μ O')
      (c * Real.sqrt (((m : ℝ) / (2 * (n : ℝ))) ^ Module.finrank ℝ (τ η).realSkew)) at h
    rw [← hskew] at h
    exact h
  let : ρ₁.IsHaarMeasure := by
    change (μ₁.map rγ.symm).IsHaarMeasure
    rw [hρ₁]
    let := sliceCentralizerMeasurableSpace D (γr γ)
    let := sliceCentralizerBorelSpace D (γr γ)
    let : O.centralizer.IsHaarMeasure := O.haar
    exact rγ.symm.isHaarMeasure_map O.centralizer
  let : ρ₁'.IsHaarMeasure := by
    change (μ₁'.map rη.symm).IsHaarMeasure
    rw [hρ₁']
    let := sliceCentralizerMeasurableSpace D (γr η)
    let := sliceCentralizerBorelSpace D (γr η)
    let : O'.centralizer.IsHaarMeasure := O'.haar
    exact rη.symm.isHaarMeasure_map O'.centralizer
  let : (ρ₁.map r).IsHaarMeasure := r.isHaarMeasure_map ρ₁
  have hr : ρ₁.map r = ρ₁' :=
    (HasSliceTraceDensity.haar_eq (HasSliceTraceDensity.map_of_algEquiv (τ γ) (τ η) aR haR hden)
      hden').symm
  have hf : ρf.map f = ρf' := by
    have hfγ : Measurable (fγ.symm : Cf γ → (τ γ).FiniteAdelicPoints) :=
      fγ.symm.continuous.measurable
    have hfη : Measurable (fη.symm : Cf η → (τ η).FiniteAdelicPoints) :=
      fη.symm.continuous.measurable
    have hf : Measurable (f : (τ γ).FiniteAdelicPoints → (τ η).FiniteAdelicPoints) :=
      f.continuous.measurable
    have hcx : Measurable (cx : Cf γ → Cf η) := cx.continuous.measurable
    change (μf.map fγ.symm).map f = (μf.map cx).map fη.symm
    rw [Measure.map_map hf hfγ, Measure.map_map hfη hcx]
    congr 1
    funext y
    apply fη.injective
    rw [Function.comp_apply, Function.comp_apply, fη.apply_symm_apply]
    have h : fη (f (fγ.symm y)) = cx (fγ (fγ.symm y)) :=
      regularTransport_centralizerConj D hdiv hγ e x hx (fγ.symm y)
    rwa [fγ.apply_symm_apply] at h
  let : IsSimpleRing A := D.simple
  let : LocallyCompactSpace Af := finiteAdeles_locallyCompactSpace ℚ
  let : T2Space Af := Shimura.t2Space_finiteAdeles ℚ
  let : SecondCountableTopology Af := finiteAdeles_secondCountableTopology ℚ
  let : SecondCountableTopology Gf := KottwitzLocal.points_secondCountableTopology σ Af
  let : SecondCountableTopology (τ γ).FiniteAdelicPoints :=
    KottwitzLocal.points_secondCountableTopology (τ γ) Af
  let : SecondCountableTopology (τ η).FiniteAdelicPoints :=
    KottwitzLocal.points_secondCountableTopology (τ η) Af
  have hν' : IsCompatible (rationalCentralizer σ η)
      (realFiniteCentralizerMeasure η μ₁' μf') Measure.count ν' := hν'
  obtain ⟨νγ, hνγ, hmassγ⟩ := exists_isCompatible_sliceProductMeasure σ γ μ₁ μf ν hν
  obtain ⟨νη, hνη, hmassη⟩ := exists_isCompatible_sliceProductMeasure σ η μ₁' μf' ν' hν'
  let q := similitudeAdelicSliceEquiv (τ γ) (τ η) a e.intertwines
  let M := sliceProductMeasure (τ γ) ρ₁ ρf
  let M' := sliceProductMeasure (τ η) ρ₁' ρf'
  have hqM : M.map q = M' := by
    change (sliceProductMeasure (τ γ) ρ₁ ρf).map q = _
    rw [sliceProductMeasure_map (τ γ) (τ η) ρ₁ ρf q r f (fun _ => rfl), hr, hf]
  have hq := similitudeAdelicSliceEquiv_map_rational (τ γ) (τ η) a e.intertwines
  let Q := LeftCosetSpace.congrHomeomorph (τ γ).rationalSliceSubgroup (τ η).rationalSliceSubgroup q hq
  have hQ : IsCompatible (τ η).rationalSliceSubgroup M' Measure.count (νγ.map Q) := by
    rw [← hqM]
    exact isCompatible_map_count q hq M νγ hνγ
  let : LocallyCompactSpace (τ η).SlicePoints := (τ η).slicePoints_locallyCompactSpace
  let : DiscreteTopology (τ η).rationalSliceSubgroup :=
    SetLike.isDiscrete_iff_discreteTopology.mp (τ η).isDiscrete_rationalSliceSubgroup
  let : IsFiniteMeasureOnCompacts (Measure.count : Measure (τ η).rationalSliceSubgroup) :=
    ⟨fun _ hK => Measure.count_apply_lt_top.mpr hK.finite_of_discrete⟩
  let : (Measure.count : Measure (τ η).rationalSliceSubgroup).IsOpenPosMeasure :=
    ⟨fun _ _ hU => Measure.count_ne_zero hU⟩
  have hQν : νγ.map Q = νη := hQ.unique (τ η).isClosed_rationalSliceSubgroup hνη
  have hQm : Measurable (Q : LeftQuotient (τ γ).rationalSliceSubgroup →
      LeftQuotient (τ η).rationalSliceSubgroup) := Q.continuous.measurable
  rw [← hmassγ, ← hmassη, ← hQν, Measure.map_apply hQm MeasurableSet.univ, Set.preimage_univ]

/-- Involutive torus transport and real–finite factorization for the regular
centralizer covolumes in the geometric side. -/
theorem regularCentralizerCovolume : RegularCentralizerCovolumeStatement D C := by
  intro hdiv
  constructor
  · intro γ η hγ _ hstable x hx c μ O O' μ₁ μ₁' hμ₁ hμ₁' μf _ _ ν ν' hν hν'
    exact regularCentralizerCovolume_eq D C hdiv γ η hγ hstable x hx μ O O' μ₁ μ₁' hμ₁ hμ₁'
      μf ν ν' hν hν'
  · intro γ hγ he μ₁ _ μf _ _ _ ν Q hν
    exact regularCentralizerCovolume_factor D C γ hγ he μ₁ μf ν Q hν

end Langlands.Shimura.KottwitzGlobal
