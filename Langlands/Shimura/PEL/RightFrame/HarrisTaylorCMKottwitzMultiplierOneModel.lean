import Langlands.Global.AdelicWeilNormOneQuotient
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzMultiplierOneSlices

/-! # The matrix unitary model of multiplier-one orbits -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

open NumberField MeasureTheory Set
open Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.Global.LeftCosetSpace
open scoped Classical

namespace Langlands.Shimura.KottwitzGlobal

open KottwitzReal

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [_root_.Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G₁" => normOne D.rationalInvolution
local notation "Gf" => AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution
local notation "U" => normOneMultiplierOne D.rationalInvolution
local notation "Λ" => rationalSubgroup D.rationalInvolution
local notation "η" => ContinuousMulEquiv.refl (normOne D.rationalInvolution)
local notation "I" => E →+* ℝ
local notation "Gᵤ" => HarrisUnitaryGroup n (E →+* ℝ) C.distinguished
local notation "e" => harrisNormOneMultiplierOneChart D C

private local instance : Fintype I := Fintype.ofFinite I

attribute [local instance high] Langlands.BaseChange.leftQuotientMeasurableSpace
attribute [local instance] Langlands.BaseChange.leftQuotient_borelSpace

private local instance : MeasurableSpace Gf := borel Gf
private local instance : BorelSpace Gf := ⟨rfl⟩

variable (μH : Measure (QuotientPoints D.rationalInvolution))
  (ν : Measure (LeftQuotient (rationalSubgroup D.rationalInvolution)))
  (hν : IsCompatible (rationalSubgroup D.rationalInvolution) μH Measure.count ν)
  (J : OpenSubgroup (AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution))

local notation "V" => Lp ℂ 2 ν
local notation "Δ" => multiplierOneSliceSubgroup D.rationalInvolution J

/-- In the matrix chart, the stabilizer of the multiplier-one orbit in
the real slice over `x` is a subgroup of the Harris unitary group. -/
def multiplierOneSliceMatrixSubgroup (x : Gf) (y : G₁) : Subgroup Gᵤ :=
  (Δ x y).map (e).toMonoidHom

local notation "Δᵤ" => multiplierOneSliceMatrixSubgroup D C J

/-- The multiplier-one orbit quotient in real group and matrix coordinates. -/
def multiplierOneSliceChart (x : Gf) (y : G₁) :
    LeftQuotient (Δ x y) ≃ₜ LeftQuotient (Δᵤ x y) :=
  congrHomeomorph (Δ x y) (Δᵤ x y) e rfl

local notation "τ" => Langlands.QuotientIntegration.rightTranslate

private theorem multiplierOneSliceChart_rightTranslate (x : Gf) (y : G₁)
    (a : (U).toSubgroup) (q : LeftQuotient (Δ x y)) :
    multiplierOneSliceChart D C J x y (τ (Δ x y) a q) =
      τ (Δᵤ x y) (e a) (multiplierOneSliceChart D C J x y q) := by
  obtain ⟨u, rfl⟩ := mk_surjective (Δ x y) q
  change mk (Δᵤ x y) (e (u * a)) = mk (Δᵤ x y) (e u * e a)
  rw [map_mul]

/-- The matrix model of a multiplier-one orbit carries the transported slice measure. -/
structure MultiplierOneSliceMatrixModel (x : Gf) (y : G₁) where
  discrete : DiscreteTopology (Δᵤ x y)
  compactQuotient : CompactSpace (LeftQuotient (Δᵤ x y))
  quotientL2 : HarrisUnitaryQuotientL2 n I C.distinguished (Δᵤ x y)
  right_invariant : ∀ g : Gᵤ, MeasurePreserving (τ (Δᵤ x y) g)
    quotientL2.measure quotientL2.measure
  chart_inverse_preserves : MeasurePreserving (multiplierOneSliceChart D C J x y).symm
    quotientL2.measure (multiplierOneSliceMeasure σ ν J x y)

local notation "Model" => MultiplierOneSliceMatrixModel D C ν J

section Transport

variable {D C μH ν J}

/-- Carry an \(L^2\) class on a multiplier-one orbit to matrix coordinates. -/
def MultiplierOneSliceMatrixModel.transport {x : Gf} {y : G₁} (M : Model x y) :
    Lp ℂ 2 (multiplierOneSliceMeasure σ ν J x y) →ₗᵢ[ℂ] Lp ℂ 2 M.quotientL2.measure :=
  Lp.compMeasurePreservingₗᵢ ℂ _ M.chart_inverse_preserves

omit [Module.Finite ℚ A] in
/-- The transport in matrix coordinates is composition with the inverse chart. -/
theorem MultiplierOneSliceMatrixModel.transport_coeFn {x : Gf} {y : G₁} (M : Model x y)
    (f : Lp ℂ 2 (multiplierOneSliceMeasure σ ν J x y)) :
    (M.transport f : LeftQuotient (Δᵤ x y) → ℂ) =ᵐ[M.quotientL2.measure]
      f ∘ (multiplierOneSliceChart D C J x y).symm :=
  Lp.coeFn_compMeasurePreserving f M.chart_inverse_preserves

include hν in
/-- The matrix transport commutes with the multiplier-one right translations. -/
theorem MultiplierOneSliceMatrixModel.transport_rightRegular {x : Gf} {y : G₁} (M : Model x y)
    (a : (U).toSubgroup) (f : Lp ℂ 2 (multiplierOneSliceMeasure σ ν J x y)) :
    M.transport (quotientRightRegular (Δ x y) (multiplierOneSliceMeasure σ ν J x y)
      (multiplierOneSliceMeasure_rightInvariant σ μH ν hν J x y) a f) =
      M.quotientL2.rightAction (e a) (M.transport f) := by
  let q := multiplierOneSliceChart D C J x y
  let μ := multiplierOneSliceMeasure σ ν J x y
  let L := M.quotientL2
  have hμ := multiplierOneSliceMeasure_rightInvariant σ μH ν hν J x y
  have hqr (z : LeftQuotient (Δᵤ x y)) :
      q.symm (τ (Δᵤ x y) (e a) z) = τ (Δ x y) a (q.symm z) := by
    apply q.injective
    rw [q.apply_symm_apply]
    exact ((multiplierOneSliceChart_rightTranslate D C J x y a (q.symm z)).trans
      (congrArg (τ (Δᵤ x y) (e a)) (q.apply_symm_apply z))).symm
  apply Lp.ext
  filter_upwards [M.transport_coeFn (quotientRightRegular (Δ x y) μ hμ a f),
    M.chart_inverse_preserves.quasiMeasurePreserving.ae_eq_comp
      (quotientRightRegular_coeFn (Δ x y) μ hμ a f),
    L.rightAction_apply (e a) (M.transport f),
    (M.right_invariant (e a)).quasiMeasurePreserving.ae_eq_comp (M.transport_coeFn f)]
      with z h1 h2 h3 h4
  exact h1.trans (h2.trans ((congrArg f (hqr z)).symm.trans (h4.symm.trans h3.symm)))

end Transport

variable [T2Space (QuotientPoints D.rationalInvolution)]
  [DiscreteTopology (rationalSubgroup D.rationalInvolution)]
  [CompactSpace (LeftQuotient (rationalSubgroup D.rationalInvolution))]
  [SecondCountableTopology (AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution)]
  [LocallyCompactSpace (AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution)]

set_option maxHeartbeats 1500000 in
/-- Every multiplier-one orbit of a level slice has a compact matrix quotient model. -/
def multiplierOneSliceMatrixModel (hJ : IsCompact (J : Set Gf)) (x : Gf) (y : G₁) :
    Model x y := by
  let Δ₀ := levelSliceSubgroup σ η J x
  let : T2Space (LeftQuotient Λ) := leftQuotient_t2Space Λ Subgroup.isClosed_of_discreteTopology
  let : ν.Regular := hν.regular
  let : ν.IsOpenPosMeasure := hν.isOpenPosMeasure
  let : IsFiniteMeasure ν := ⟨isCompact_univ.measure_lt_top⟩
  let : T2Space G₁ := t2Space_normOne σ
  let : LocallyCompactSpace G₁ := locallyCompactSpace_normOne σ
  let : DiscreteTopology Δ₀ := discreteTopology_levelSliceSubgroup σ η J x hJ
  let : CompactSpace (LeftQuotient Δ₀) := compactSpace_levelSliceQuotient σ η J x
  let : DiscreteTopology (Δ x y) := discreteTopology_openSubgroupStabilizer Δ₀ U y
  let : CompactSpace (LeftQuotient (Δ x y)) := compactSpace_openSubgroupOrbit Δ₀ U y
  let q := multiplierOneSliceChart D C J x y
  let : CompactSpace (LeftQuotient (Δᵤ x y)) := q.compactSpace
  let : DiscreteTopology (Δᵤ x y) := SetLike.isDiscrete_iff_discreteTopology.mp
    ((SetLike.isDiscrete_iff_discreteTopology.mpr
      (inferInstance : DiscreteTopology (Δ x y))).image (e).toHomeomorph.isInducing)
  let μx := levelSliceMeasure σ η J x ν
  let : μx.IsOpenPosMeasure := isOpenPosMeasure_levelSliceMeasure σ η J x ν
  let μ := multiplierOneSliceMeasure σ ν J x y
  have hμ := multiplierOneSliceMeasure_rightInvariant σ μH ν hν J x y
  let : IsFiniteMeasure μ := openSubgroupOrbitMeasure_finite Δ₀ U μx y
  let : μ.IsOpenPosMeasure := openSubgroupOrbitMeasure_openPos Δ₀ U μx y
  let m := μ.map q
  let : IsFiniteMeasure m := Measure.isFiniteMeasure_map μ _
  let : m.IsOpenPosMeasure := q.continuous.isOpenPosMeasure_map (μ := μ) q.surjective
  have hq (a : (U).toSubgroup) (z : LeftQuotient (Δ x y)) :
      q (τ (Δ x y) a z) = τ (Δᵤ x y) (e a) (q z) :=
    multiplierOneSliceChart_rightTranslate D C J x y a z
  have hm (g : Gᵤ) : MeasurePreserving (τ (Δᵤ x y) g) m m := by
    let a := (e).symm g
    have hcomp : (τ (Δᵤ x y) g) ∘ q = q ∘ τ (Δ x y) a := by
      funext z
      simpa only [Function.comp_apply, ContinuousMulEquiv.apply_symm_apply, a]
        using (hq a z).symm
    refine ⟨(τ (Δᵤ x y) g).continuous.measurable, ?_⟩
    change Measure.map (τ (Δᵤ x y) g) (μ.map q) = μ.map q
    rw [Measure.map_map (τ (Δᵤ x y) g).continuous.measurable q.continuous.measurable,
      hcomp, ← Measure.map_map q.continuous.measurable (hμ a).measurable, (hμ a).map_eq]
  let : T2Space (LeftQuotient (Δᵤ x y)) :=
    leftQuotient_t2Space (Δᵤ x y) Subgroup.isClosed_of_discreteTopology
  let : SecondCountableTopology G₁ := secondCountableTopology_normOne σ
  let : SecondCountableTopology ↥((normOneMultiplierOne σ).toSubgroup) :=
    (U).isOpen.isOpenEmbedding_subtypeVal.isEmbedding.secondCountableTopology
  let : SecondCountableTopology Gᵤ := (e).toHomeomorph.symm.secondCountableTopology
  let : SecondCountableTopology (LeftQuotient (Δᵤ x y)) :=
    TopologicalSpace.Quotient.secondCountableTopology
      (leftQuotient_isOpenQuotientMap (Δᵤ x y)).isOpenMap
  let : m.Regular := inferInstance
  let L := harrisUnitaryQuotientL2OfInvariantMeasure n I C.distinguished (Δᵤ x y) m hm
    (continuous_quotientRightRegular_apply (Δᵤ x y) m hm)
  have hqinv : MeasurePreserving q.symm m μ := by
    refine ⟨q.symm.continuous.measurable, ?_⟩
    change Measure.map q.symm (μ.map q) = μ
    rw [Measure.map_map q.symm.continuous.measurable q.continuous.measurable,
      q.symm_comp_self, Measure.map_id]
  exact ⟨inferInstance, inferInstance, L, hm, hqinv⟩

set_option maxHeartbeats 800000 in
/-- The multiplier-one intertwiner detecting a given nonzero level-fixed
vector can be realized in the Hilbert space of a compact matrix unitary quotient. -/
theorem exists_multiplierOneMatrixIntertwiner (hJ : IsCompact (J : Set Gf))
    (w : V) (hw : w ∈ quotientLevelFixed σ μH ν hν J.toSubgroup) (hw₀ : w ≠ 0) :
    ∃ B : Subgroup Gᵤ, ∃ (_ : DiscreteTopology B) (_ : CompactSpace (LeftQuotient B))
        (L : HarrisUnitaryQuotientL2 n I C.distinguished B)
        (R : V →L[ℂ] Lp ℂ 2 L.measure),
      R w ≠ 0 ∧ ∀ (a : (U).toSubgroup) (f : V),
        R (quotientMultiplierOneAction σ μH ν hν a f) = L.rightAction (e a) (R f) := by
  obtain ⟨x, y, R, hR₀, hR⟩ := exists_multiplierOneSliceIntertwiner σ μH ν hν J hJ w hw hw₀
  let M := multiplierOneSliceMatrixModel D C μH ν hν J hJ x y
  refine ⟨Δᵤ x y, M.discrete, M.compactQuotient, M.quotientL2,
    M.transport.toContinuousLinearMap.comp R, ?_, ?_⟩
  · intro h
    have h' : M.transport (R w) = 0 := h
    exact hR₀ (M.transport.injective (h'.trans M.transport.map_zero.symm))
  · intro a f
    change M.transport (R (quotientMultiplierOneAction σ μH ν hν a f)) =
      M.quotientL2.rightAction (e a) (M.transport (R f))
    rw [hR]
    exact M.transport_rightRegular hν a (R f)

end Langlands.Shimura.KottwitzGlobal
