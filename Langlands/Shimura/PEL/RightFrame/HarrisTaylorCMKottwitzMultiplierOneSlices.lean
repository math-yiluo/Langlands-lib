import Langlands.Global.OpenSubgroupLeftCosetL2
import Langlands.Shimura.PEL.HarrisKottwitzMultiplierOne
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzSliceConstituent

/-! # Multiplier-one orbit models of the real level slices -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

open MeasureTheory Set
open Langlands.Analysis Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.TraceFormula.L2Factorization
open Langlands.Global.LeftCosetSpace

namespace Langlands.Shimura.KottwitzGlobal

open KottwitzReal

variable {A : Type} [Ring A] [Algebra ℚ A] [Module.Finite ℚ A]
  (σ : AlgebraInvolution ℚ A)

local notation "G₁" => normOne σ
local notation "Gf" => AlgebraInvolution.FiniteAdelicPoints σ
local notation "H" => QuotientPoints σ
local notation "Λ" => rationalSubgroup σ
local notation "Q" => LeftQuotient (rationalSubgroup σ)
local notation "U" => normOneMultiplierOne σ
local notation "η" => ContinuousMulEquiv.refl (normOne σ)

attribute [local instance high] Langlands.BaseChange.leftQuotientMeasurableSpace
attribute [local instance] Langlands.BaseChange.leftQuotient_borelSpace

private local instance : MeasurableSpace Gf := borel Gf
private local instance : BorelSpace Gf := ⟨rfl⟩

variable (μH : Measure (QuotientPoints σ)) (ν : Measure (LeftQuotient (rationalSubgroup σ)))
  (hν : IsCompatible (rationalSubgroup σ) μH Measure.count ν)
  (J : OpenSubgroup (AlgebraInvolution.FiniteAdelicPoints σ))

local notation "V" => Lp ℂ 2 ν
local notation "α" => quotientRealAction σ μH ν hν

/-- The real right-regular action restricted to multiplier one. -/
def quotientMultiplierOneAction : ↥((normOneMultiplierOne σ).toSubgroup) →* (V →L[ℂ] V) :=
  (α).comp (U).toSubgroup.subtype

local notation "αU" => quotientMultiplierOneAction σ μH ν hν
local notation "Δ" => levelSliceSubgroup σ η J
local notation "νx(" x ")" => levelSliceMeasure σ η J x ν

/-- In the real quotient over the finite coset of `x`, the subgroup
stabilizing the multiplier-one orbit of the point represented by `y`. -/
def multiplierOneSliceSubgroup (x : Gf) (y : G₁) : Subgroup ↥((normOneMultiplierOne σ).toSubgroup) :=
  openSubgroupStabilizer (Δ x) U y

local notation "ΔU" => multiplierOneSliceSubgroup σ J

/-- The multiplier-one quotient measure on an orbit inside the real slice. -/
def multiplierOneSliceMeasure (x : Gf) (y : G₁) : Measure (LeftQuotient (ΔU x y)) :=
  openSubgroupOrbitMeasure (Δ x) U νx(x) y

local notation "νxy" => multiplierOneSliceMeasure σ ν J

include hν in
theorem multiplierOneSliceMeasure_rightInvariant (x : Gf) (y : G₁) :
    ∀ a : (U).toSubgroup,
      MeasurePreserving (Langlands.QuotientIntegration.rightTranslate (ΔU x y) a)
        (νxy x y) (νxy x y) :=
  openSubgroupOrbitMeasure_rightInvariant (Δ x) U νx(x)
    (levelSliceMeasure_rightInvariant σ η J x ν hν.right_invariant) y

/-- Restriction to a multiplier-one orbit of a real slice, using the
adjoint of the slice embedding. -/
def multiplierOneSliceRestriction (x : Gf) (y : G₁) : V →L[ℂ] Lp ℂ 2 (νxy x y) :=
  (openSubgroupOrbitPullback (Δ x) U νx(x) y).comp
    (levelSliceEmbedding σ η J x ν).toContinuousLinearMap.adjoint

local notation "R" => multiplierOneSliceRestriction σ ν J

include hν in
/-- Slice restriction intertwines the real right translations by multiplier-one elements. -/
theorem multiplierOneSliceRestriction_intertwines (x : Gf) (y : G₁)
    (a : (U).toSubgroup) (f : V) :
    R x y (αU a f) = quotientRightRegular (ΔU x y) (νxy x y)
      (multiplierOneSliceMeasure_rightInvariant σ μH ν hν J x y) a (R x y f) := by
  let E := (levelSliceEmbedding σ η J x ν).toContinuousLinearMap
  let β := quotientRightRegular (Δ x) νx(x)
    (levelSliceMeasure_rightInvariant σ η J x ν hν.right_invariant)
  have hα (g : G₁) :=
    (LinearMap.norm_map_iff_inner_map_map (α g).toLinearMap).mp
      (norm_quotientRightRegular_apply Λ ν hν.right_invariant ((g, 1) : H))
  have hβ (g : G₁) :=
    (LinearMap.norm_map_iff_inner_map_map (β g).toLinearMap).mp
      (norm_quotientRightRegular_apply (Δ x) νx(x)
        (levelSliceMeasure_rightInvariant σ η J x ν hν.right_invariant) g)
  have hE (g : G₁) (f : Lp ℂ 2 νx(x)) : E (β g f) = α g (E f) :=
    levelSliceEmbedding_rightRegular σ η J x ν hν.right_invariant g f
  have hEadj := Langlands.Archimedean.adjoint_mem_boundedIntertwiners β α hβ hα ⟨E, hE⟩
  change openSubgroupOrbitPullback (Δ x) U νx(x) y (E.adjoint (α a f)) = _
  rw [hEadj a f]
  exact openSubgroupOrbitPullback_rightRegular (Δ x) U νx(x)
    (levelSliceMeasure_rightInvariant σ η J x ν hν.right_invariant) y a (E.adjoint f)

variable [T2Space (QuotientPoints σ)] [DiscreteTopology (rationalSubgroup σ)]
  [CompactSpace (LeftQuotient (rationalSubgroup σ))]
  [SecondCountableTopology (AlgebraInvolution.FiniteAdelicPoints σ)]
  [LocallyCompactSpace (AlgebraInvolution.FiniteAdelicPoints σ)]

set_option maxHeartbeats 800000 in
/-- Extension of the restricted level-fixed vector back to the full quotient is
equal almost everywhere to multiplication by the slice indicator. -/
theorem levelSliceEmbedding_adjoint_coeFn (hJ : IsCompact (J : Set Gf))
    (x : Gf) (w : V) (hw : w ∈ quotientLevelFixed σ μH ν hν J.toSubgroup) :
    (levelSliceEmbedding σ η J x ν
      ((levelSliceEmbedding σ η J x ν).toContinuousLinearMap.adjoint w) : Q → ℂ) =ᵐ[ν]
      (levelSlice σ J x).indicator w := by
  let : T2Space Q := leftQuotient_t2Space Λ Subgroup.isClosed_of_discreteTopology
  let : ν.Regular := hν.regular
  let : T2Space G₁ := t2Space_normOne σ
  let : LocallyCompactSpace G₁ := locallyCompactSpace_normOne σ
  let : SecondCountableTopology G₁ := secondCountableTopology_normOne σ
  let := discreteTopology_levelSliceSubgroup σ η J x hJ
  obtain ⟨κ, _, hκ, hκJ⟩ := exists_levelProbability J hJ
  obtain ⟨φ, hφ⟩ := exists_levelSliceEmbedding_ae_eq_indicator σ η J x κ ν hν.right_invariant
    Subgroup.isClosed_of_discreteTopology hκ hκJ w hw
  let E := (levelSliceEmbedding σ η J x ν).toContinuousLinearMap
  have hadj : E.adjoint w = φ := by
    apply ext_inner_left ℂ
    intro ψ
    rw [ContinuousLinearMap.adjoint_inner_right]
    calc
      inner ℂ (E ψ) w = inner ℂ (E ψ) (E φ) := by
        rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hφ, levelSliceEmbedding_coeFn σ η J x ν ψ] with q hqφ hqψ
        by_cases hqU : q ∈ levelSlice σ J x
        · rw [indicator_of_mem hqU] at hqφ
          change E φ q = w q at hqφ
          change inner ℂ (E ψ q) (w q) = inner ℂ (E ψ q) (E φ q)
          rw [← hqφ]
        · rw [indicator_of_notMem hqU] at hqψ
          change inner ℂ (E ψ q) (w q) = inner ℂ (E ψ q) (E φ q)
          rw [show E ψ q = 0 from hqψ, inner_zero_left, inner_zero_left]
      _ = inner ℂ ψ φ := (levelSliceEmbedding σ η J x ν).inner_map_map ψ φ
  change (E (E.adjoint w) : Q → ℂ) =ᵐ[ν] _
  rw [hadj]
  exact hφ

set_option maxHeartbeats 800000 in
/-- A nonzero vector fixed by the finite level has nonzero image under a
bounded real intertwiner into some multiplier-one orbit quotient. -/
theorem exists_multiplierOneSliceIntertwiner (hJ : IsCompact (J : Set Gf))
    (w : V) (hw : w ∈ quotientLevelFixed σ μH ν hν J.toSubgroup) (hw₀ : w ≠ 0) :
    ∃ (x : Gf) (y : G₁) (r : V →L[ℂ] Lp ℂ 2 (νxy x y)),
      r w ≠ 0 ∧ ∀ (a : (U).toSubgroup) (f : V),
        r (αU a f) = quotientRightRegular (ΔU x y) (νxy x y)
          (multiplierOneSliceMeasure_rightInvariant σ μH ν hν J x y) a (r f) := by
  let : T2Space Q := leftQuotient_t2Space Λ Subgroup.isClosed_of_discreteTopology
  let : ν.Regular := hν.regular
  let : T2Space G₁ := t2Space_normOne σ
  let : LocallyCompactSpace G₁ := locallyCompactSpace_normOne σ
  let : SecondCountableTopology G₁ := secondCountableTopology_normOne σ
  obtain ⟨κ, _, hκ, hκJ⟩ := exists_levelProbability J hJ
  obtain ⟨x, φ, hφ⟩ : ∃ (x : Gf) (φ : Lp ℂ 2 νx(x)),
      inner ℂ (levelSliceEmbedding σ η J x ν φ) w ≠ 0 := by
    by_contra hn
    apply hw₀
    refine eq_zero_of_inner_levelSliceEmbedding_eq_zero σ η J κ ν hν.right_invariant
      hJ hκ hκJ w hw (fun x φ => ?_)
    by_contra h
    exact hn ⟨x, φ, h⟩
  let : CompactSpace (LeftQuotient (Δ x)) := compactSpace_levelSliceQuotient σ η J x
  let E := (levelSliceEmbedding σ η J x ν).toContinuousLinearMap
  have hwx : E.adjoint w ≠ 0 := by
    intro h
    apply hφ
    change inner ℂ (E φ) w = 0
    rw [← ContinuousLinearMap.adjoint_inner_right, h, inner_zero_right]
  obtain ⟨y, hy⟩ : ∃ y : G₁, R x y w ≠ 0 := by
    by_contra h
    apply hwx
    exact eq_zero_of_openSubgroupOrbitPullback_eq_zero (Δ x) U νx(x) (E.adjoint w)
      (fun y => not_ne_iff.mp (fun hy => h ⟨y, hy⟩))
  exact ⟨x, y, R x y, hy, multiplierOneSliceRestriction_intertwines σ μH ν hν J x y⟩

end Langlands.Shimura.KottwitzGlobal
