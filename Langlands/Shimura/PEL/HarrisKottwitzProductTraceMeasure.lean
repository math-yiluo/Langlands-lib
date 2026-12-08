import Langlands.Shimura.PEL.HarrisKottwitzCompactTrace
import Langlands.Shimura.PEL.HarrisKottwitzHaarScaling
import Langlands.BaseChange.TraceDistributionHaarScaling

/-! # Product Haar normalization of the Harris geometric expansion -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory NumberField
open scoped CategoryTheory.MonObj NNReal
open Langlands.BaseChange Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Shimura.KottwitzReal

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzGlobal

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

variable {A : Type} [Ring A] [Algebra ℚ A] [Module.Finite ℚ A]
  {σ : AlgebraInvolution ℚ A}
  {m : Measure (QuotientPoints σ)} {f : σ.Points ℝ → ℂ} {φ : σ.FiniteAdelicPoints → ℂ}

/-- Scaling the ambient Haar measure keeps the rational covolumes and scales the
orbital quotient measures. -/
def GeometricSide.rescaleAmbient (S : GeometricSide σ m f φ) {c : ℝ≥0} (hc : c ≠ 0) :
    GeometricSide σ (c • m) f φ where
  count := S.count
  rep := S.rep
  distinct := S.distinct
  covers := S.covers
  centralizerMeasure := S.centralizerMeasure
  rightInvariant := S.rightInvariant
  finiteOnCompacts := S.finiteOnCompacts
  openPos := S.openPos
  quotientMeasure i := c • S.quotientMeasure i
  rationalQuotientMeasure := S.rationalQuotientMeasure
  compatible i := (S.compatible i).smul_ambient hc
  rationalCompatible := S.rationalCompatible

theorem GeometricSide.rescaleAmbient_value (S : GeometricSide σ m f φ)
    {c : ℝ≥0} (hc : c ≠ 0) : (S.rescaleAmbient hc).value = (c : ℂ) * S.value := by
  rw [GeometricSide.value, GeometricSide.value, Finset.mul_sum]
  change (∑ i : Fin S.count, ((S.rationalQuotientMeasure i Set.univ).toReal : ℂ) *
    orbitalIntegral (rationalPoint σ (S.rep i)) (c • S.quotientMeasure i)
      (orbitTest σ f φ (S.rep i))) = _
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [orbitalIntegral, twistedOrbitalIntegral, integral_smul_nnreal_measure,
    NNReal.smul_def, Complex.real_smul]
  ring

end Langlands.Shimura.KottwitzGlobal

namespace Langlands.Shimura.CentralSimpleUnitaryData

open KottwitzGlobal

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

local notation "G" => D.rationalGroupScheme
local notation "σ" => D.rationalInvolution
local notation "G₁" => (normOne σ)
local notation "Gf" => D.rationalInvolution.FiniteAdelicPoints
local notation "H" => normOneSubgroup ℚ G

/-- The finite adelic factor is second countable in the Harris quotient chart. -/
theorem secondCountableTopology_finiteAdelicPoints (hD : D.IsDivision)
    (hG : IsConnectedReductive G) : SecondCountableTopology Gf := by
  let := D.finite_rat
  let e : H ≃ₜ* QuotientPoints σ := D.normOneAdelicPointsContinuousEquiv hD hG
  let : SecondCountableTopology (QuotientPoints σ) := e.symm.toHomeomorph.secondCountableTopology
  let : SecondCountableTopology (G₁ × Gf) :=
    inferInstanceAs (SecondCountableTopology (QuotientPoints σ))
  exact (isEmbedding_prodMkRight (1 : G₁)).secondCountableTopology

set_option maxHeartbeats 1300000 in
/-- The product with prescribed real Haar measure and finite level volume one
is a positive scalar multiple of the canonical quotient Haar measure. -/
theorem exists_normOneQuotientPointsProductHaar (hD : D.IsDivision) (hG : IsConnectedReductive G)
    (m₁ : Measure G₁) (hm₁ : m₁.IsHaarMeasure) (K : Subgroup Gf)
    (hKc : IsCompact (K : Set Gf)) (hKo : IsOpen (K : Set Gf)) :
    letI : MeasurableSpace Gf := borel Gf
    ∃ (mf : Measure Gf) (c : ℝ≥0), mf.IsHaarMeasure ∧ mf (K : Set Gf) = 1 ∧ c ≠ 0 ∧
      let m : Measure (QuotientPoints σ) :=
        Measure.map (fun x : G₁ × Gf => (x : QuotientPoints σ)) (m₁.prod mf)
      IsProductHaar σ m₁ K m ∧ m = c • D.normOneQuotientPointsHaar hD hG := by
  let := D.finite_rat
  let : MeasurableSpace Gf := borel Gf
  let : BorelSpace Gf := ⟨rfl⟩
  let : T2Space G₁ := t2Space_normOne σ
  let : LocallyCompactSpace G₁ := locallyCompactSpace_normOne σ
  let e : H ≃ₜ* QuotientPoints σ := D.normOneAdelicPointsContinuousEquiv hD hG
  let : SecondCountableTopology Gf := D.secondCountableTopology_finiteAdelicPoints hD hG
  let : SecondCountableTopology (QuotientPoints σ) := e.symm.toHomeomorph.secondCountableTopology
  let : LocallyCompactSpace (QuotientPoints σ) :=
    inferInstanceAs (LocallyCompactSpace (G₁ × Gf))
  let : m₁.IsHaarMeasure := hm₁
  let B : TopologicalSpace.PositiveCompacts Gf :=
    ⟨⟨K, hKc⟩, by
      change (interior (K : Set Gf)).Nonempty
      rw [hKo.interior_eq]
      exact ⟨1, K.one_mem⟩⟩
  let mf : Measure Gf := Measure.haarMeasure B
  have hmf : mf (K : Set Gf) = 1 := Measure.haarMeasure_self (K₀ := B)
  let i : (G₁ × Gf) ≃ₜ* QuotientPoints σ := ContinuousMulEquiv.refl _
  let m : Measure (QuotientPoints σ) := Measure.map i (m₁.prod mf)
  let : m.IsHaarMeasure := i.isHaarMeasure_map _
  let m₀ := D.normOneQuotientPointsHaar hD hG
  let : m₀.IsHaarMeasure := e.isHaarMeasure_map (Measure.haar : Measure H)
  let : (Measure.haar : Measure H).IsMulRightInvariant :=
    normOneHaarRightInvariant ℚ G hG.smooth hG.connectedSpace
  let : m₀.IsMulRightInvariant := isMulRightInvariant_map e (Measure.haar : Measure H)
  obtain ⟨c, hc, h⟩ := exists_eq_smul_of_isHaarMeasure m m₀
  have hr : m.IsMulRightInvariant := h.symm ▸ inferInstanceAs ((c • m₀).IsMulRightInvariant)
  refine ⟨mf, c, inferInstance, hmf, hc, ?_⟩
  change IsProductHaar σ m₁ K m ∧ m = c • m₀
  refine ⟨⟨inferInstance, hr, ?_⟩, h⟩
  intro S hS
  let p : (G₁ × Gf) → QuotientPoints σ := i
  let q : QuotientPoints σ → (G₁ × Gf) := i.symm
  have hp : @Measurable (G₁ × Gf) (QuotientPoints σ) _ _ p :=
    i.toHomeomorph.continuous.measurable
  have hq : @Measurable (QuotientPoints σ) (G₁ × Gf) _ _ q :=
    i.symm.toHomeomorph.continuous.measurable
  have hSK := hq (hS.prod hKo.measurableSet)
  change Measure.map p (m₁.prod mf) (q ⁻¹' (S ×ˢ (K : Set Gf))) = m₁ S
  rw [Measure.map_apply hp hSK]
  change m₁.prod mf (S ×ˢ (K : Set Gf)) = m₁ S
  rw [Measure.prod_prod, hmf, mul_one]

end Langlands.Shimura.CentralSimpleUnitaryData
