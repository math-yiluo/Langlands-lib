import Langlands.Shimura.PEL.HarrisKottwitzCentralizerQuotient
import Langlands.Shimura.PEL.HarrisKottwitzProductOrbit

/-! # Product measures in centralizer algebra coordinates -/

noncomputable section

open MeasureTheory MeasureTheory.Measure

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.AlgebraInvolution

attribute [local instance] finiteAdelicBorel

variable {A : Type} [Ring A] [Algebra ℚ A] (σ : AlgebraInvolution ℚ A)

private local instance : BorelSpace σ.FiniteAdelicPoints := ⟨rfl⟩

/-- The product measure on the adelic slice, with its Borel measurable structure. -/
def sliceProductMeasure (μ₁ : Measure σ.realSlice) (μf : Measure σ.FiniteAdelicPoints) :
    Measure σ.SlicePoints :=
  (μ₁.prod μf).map (fun x : σ.realSlice × σ.FiniteAdelicPoints => (x : σ.SlicePoints))

theorem isSliceProductHaar_sliceProductMeasure [Module.Finite ℚ A]
    [SecondCountableTopology σ.realSlice] [SecondCountableTopology σ.FiniteAdelicPoints]
    (μ₁ : Measure σ.realSlice) (μf : Measure σ.FiniteAdelicPoints)
    [μ₁.IsHaarMeasure] [μf.IsHaarMeasure] [SFinite μf] :
    σ.IsSliceProductHaar μ₁ μf (sliceProductMeasure σ μ₁ μf) := by
  let e : σ.realSlice × σ.FiniteAdelicPoints ≃ₜ* σ.SlicePoints := ContinuousMulEquiv.refl _
  refine ⟨inferInstance, inferInstance, ?_, ?_⟩
  · exact e.isHaarMeasure_map (μ₁.prod μf)
  · intro S T hS hT
    exact (MeasurableEquiv.map_apply (μ := μ₁.prod μf) e.toHomeomorph.toMeasurableEquiv
      (S ×ˢ T : Set σ.SlicePoints)).trans (Measure.prod_prod S T)

/-- A product of real and finite slice equivalences carries the product
measure to the product of the factor pushforwards. -/
theorem sliceProductMeasure_map {B : Type} [Ring B] [Algebra ℚ B] (τ : AlgebraInvolution ℚ B)
    [SecondCountableTopology σ.FiniteAdelicPoints] [SecondCountableTopology τ.FiniteAdelicPoints]
    (μ₁ : Measure σ.realSlice) (μf : Measure σ.FiniteAdelicPoints) [SFinite μf]
    (e : σ.SlicePoints ≃ₜ* τ.SlicePoints) (r : σ.realSlice ≃ₜ* τ.realSlice)
    (f : σ.FiniteAdelicPoints ≃ₜ* τ.FiniteAdelicPoints)
    (he : ∀ x : σ.SlicePoints, e x = ((r x.1, f x.2) : τ.SlicePoints)) :
    (sliceProductMeasure σ μ₁ μf).map e = sliceProductMeasure τ (μ₁.map r) (μf.map f) := by
  let : BorelSpace τ.FiniteAdelicPoints := ⟨rfl⟩
  let i : σ.realSlice × σ.FiniteAdelicPoints ≃ₜ* σ.SlicePoints := ContinuousMulEquiv.refl _
  let j : τ.realSlice × τ.FiniteAdelicPoints ≃ₜ* τ.SlicePoints := ContinuousMulEquiv.refl _
  have hi : Measurable (i : σ.realSlice × σ.FiniteAdelicPoints → σ.SlicePoints) :=
    i.continuous.measurable
  have hj : Measurable (j : τ.realSlice × τ.FiniteAdelicPoints → τ.SlicePoints) :=
    j.continuous.measurable
  have h₁ : Measurable (r : σ.realSlice → τ.realSlice) := r.continuous.measurable
  have hf : Measurable (f : σ.FiniteAdelicPoints → τ.FiniteAdelicPoints) := f.continuous.measurable
  have hE : Measurable (e : σ.SlicePoints → τ.SlicePoints) := e.continuous.measurable
  change ((μ₁.prod μf).map i).map e = ((μ₁.map r).prod (μf.map f)).map j
  rw [Measure.map_map hE hi, Measure.map_prod_map μ₁ μf h₁ hf, Measure.map_map hj (h₁.prodMap hf)]
  exact congrArg (fun g => (μ₁.prod μf).map g) (funext fun x => he (i x))

end Langlands.Shimura.AlgebraInvolution

namespace Langlands.Shimura.KottwitzGlobal

open Langlands.BaseChange Langlands.Global Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.Shimura.AlgebraInvolution Langlands.Shimura.KottwitzReal

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace finiteAdelicBorel

variable {A : Type} [Ring A] [Algebra ℚ A] [Module.Finite ℚ A]
  (σ : AlgebraInvolution ℚ A) (γ : σ.similitudes)

local notation "τ" => σ.similitudeCentralizerInvolution γ
local notation "Af" => FiniteAdeles ℚ
local notation "G₁" => normOne σ
local notation "Gf" => σ.FiniteAdelicPoints
local notation "H" => QuotientPoints σ
local notation "C₁" => twistedCentralizer (MonoidHom.id G₁) (normalized σ (σ.diagonalPoints ℝ γ))
local notation "Cf" => twistedCentralizer (MonoidHom.id Gf) (σ.finiteAdelicDiagonal γ)

private local instance {B : Type} [Ring B] [Algebra ℚ B] (s : AlgebraInvolution ℚ B) :
    BorelSpace s.FiniteAdelicPoints := ⟨rfl⟩

variable [SecondCountableTopology (normOne σ)] [SecondCountableTopology σ.FiniteAdelicPoints]
  [SecondCountableTopology (σ.similitudeCentralizerInvolution γ).FiniteAdelicPoints]

omit [Module.Finite ℚ A] in
/-- Pulling back the factor Haar measures gives the product measure on the
adelic slice of the centralizer algebra. -/
theorem map_productCentralizerMeasure_sliceProductEquiv
    (μ₁ : Measure C₁) (μf : Measure Cf) [SFinite μf] :
    (realFiniteCentralizerMeasure (σ := σ) γ μ₁ μf).map (centralizerSliceProductEquiv σ γ).symm =
      sliceProductMeasure (τ) (μ₁.map (centralizerSliceEquiv σ γ).symm)
        (μf.map (σ.similitudeCentralizerPointsContinuousEquiv γ Af).symm) := by
  let e := centralizerSliceProductEquiv σ γ
  let r := centralizerSliceEquiv σ γ
  let f : (τ).FiniteAdelicPoints ≃ₜ* Cf := σ.similitudeCentralizerPointsContinuousEquiv γ Af
  let P := (prodSubgroupHomeomorph C₁ Cf).symm
  let h : G₁ × Gf ≃ₜ* H := ContinuousMulEquiv.refl _
  let j : ((C₁).prod Cf) ≃ₜ* centralizer σ γ :=
    twistedCentralizerProductEquiv h (MonoidHom.id G₁) (MonoidHom.id Gf) (MonoidHom.id H)
      (fun _ => rfl) (rationalPoint σ γ)
  let ι : (τ).realSlice × (τ).FiniteAdelicPoints ≃ₜ* (τ).SlicePoints := ContinuousMulEquiv.refl _
  let : SecondCountableTopology C₁ := TopologicalSpace.Subtype.secondCountableTopology (C₁ : Set G₁)
  let : SecondCountableTopology Cf := TopologicalSpace.Subtype.secondCountableTopology (Cf : Set Gf)
  have hr : Measurable (r.symm : C₁ → (τ).realSlice) := r.symm.continuous.measurable
  have hf : Measurable (f.symm : Cf → (τ).FiniteAdelicPoints) := f.symm.continuous.measurable
  have hP : Measurable (P : C₁ × Cf → (C₁).prod Cf) := P.continuous.measurable
  have hj : Measurable (j : (C₁).prod Cf → centralizer σ γ) := j.continuous.measurable
  have he : Measurable (e.symm : centralizer σ γ → (τ).SlicePoints) := e.symm.continuous.measurable
  have hι : Measurable (ι : (τ).realSlice × (τ).FiniteAdelicPoints → (τ).SlicePoints) :=
    ι.continuous.measurable
  change (((μ₁.prod μf).map P).map j).map e.symm =
    ((μ₁.map r.symm).prod (μf.map f.symm)).map ι
  rw [Measure.map_map hj hP, Measure.map_map he (hj.comp hP), Measure.map_prod_map μ₁ μf hr hf,
    Measure.map_map hι (hr.prodMap hf)]
  rfl

/-- The compatible rational quotient measure has the same mass in the
centralizer algebra's adelic slice coordinates. -/
theorem exists_isCompatible_sliceProductMeasure
    (μ₁ : Measure C₁) (μf : Measure Cf) [SFinite μf]
    (ν : Measure (LeftQuotient (rationalCentralizer σ γ)))
    (hν : IsCompatible (rationalCentralizer σ γ) (realFiniteCentralizerMeasure (σ := σ) γ μ₁ μf)
      Measure.count ν) :
    ∃ ν' : Measure (LeftQuotient (τ).rationalSliceSubgroup),
      IsCompatible (τ).rationalSliceSubgroup
        (sliceProductMeasure (τ) (μ₁.map (centralizerSliceEquiv σ γ).symm)
          (μf.map (σ.similitudeCentralizerPointsContinuousEquiv γ Af).symm)) Measure.count ν' ∧
      ν' Set.univ = ν Set.univ := by
  let e := centralizerSliceProductEquiv σ γ
  have hmap : (rationalCentralizer σ γ).map e.symm.toMonoidHom = (τ).rationalSliceSubgroup := by
    rw [← centralizerSliceProductEquiv_map_rational σ γ, Subgroup.map_map]
    rw [show e.symm.toMonoidHom.comp e.toMonoidHom = MonoidHom.id (τ).SlicePoints from
      MonoidHom.ext e.symm_apply_apply, Subgroup.map_id]
  let q := LeftCosetSpace.congrHomeomorph (rationalCentralizer σ γ) (τ).rationalSliceSubgroup
    e.symm hmap
  have hc := isCompatible_map_count e.symm hmap (realFiniteCentralizerMeasure (σ := σ) γ μ₁ μf) ν hν
  refine ⟨ν.map q, ?_, ?_⟩
  · simpa only [e, map_productCentralizerMeasure_sliceProductEquiv] using hc
  · have hq : Measurable (q : LeftQuotient (rationalCentralizer σ γ) →
        LeftQuotient (τ).rationalSliceSubgroup) := q.continuous.measurable
    rw [Measure.map_apply hq MeasurableSet.univ, Set.preimage_univ]

end Langlands.Shimura.KottwitzGlobal
