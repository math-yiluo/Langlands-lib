import Langlands.Representation.Archimedean.IndexTwoInduction
import Langlands.Shimura.PEL.HarrisKottwitzCentralizerHaar
import Langlands.Shimura.PEL.HarrisKottwitzRankTwoExchange
import Langlands.Shimura.PEL.HarrisSignedNormOneChart
import Langlands.Shimura.Unitary.HarrisBallExchangeRigidity

/-! # The induced action on the signed norm-one group in rank two

See the paired Markdown.
-/

noncomputable section

open NumberField Algebra MeasureTheory MeasureTheory.Measure Langlands.Archimedean
open scoped Classical InnerProductSpace

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

open AlgebraInvolution

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  (D : CentralSimpleUnitaryData E F A 2)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution 2 Φ)

local notation "I" => E →+* ℝ
local notation "σ" => D.rationalInvolution
local notation "G₁" => ↥(normOne σ)
local notation "H" => normOneUnitary σ

variable (hplace : ∀ i : E →+* ℝ, i = C.distinguished)

/-- A norm-one real point lifting the rank-two exchange matrices at the only real place. -/
def harrisSignedExchange : G₁ :=
  ⟨(harrisRankTwoExchange D C hplace).choose, by
    change (multiplier σ (harrisRankTwoExchange D C hplace).choose) ^ 2 = 1
    rw [(harrisRankTwoExchange D C hplace).choose_spec.1]
    norm_num⟩

theorem harrisSignedExchange_matrix (i : I) :
    pointMatrices D C (harrisSignedExchange D C hplace).val i = harrisExchangeMatrix :=
  (harrisRankTwoExchange D C hplace).choose_spec.2 i

theorem harrisSignedExchange_not_mem : harrisSignedExchange D C hplace ∉ H := by
  intro h
  have hν : multiplier σ (harrisSignedExchange D C hplace).val = -1 :=
    (harrisRankTwoExchange D C hplace).choose_spec.1
  change multiplier σ (harrisSignedExchange D C hplace).val = 1 at h
  have h' := congrArg (fun x : ℝˣ => (x : ℝ)) (hν.symm.trans h)
  norm_num at h'

include hplace in
theorem normOneUnitary_index_of_singlePlace : (H).index = 2 := by
  refine (normOneUnitary_eq_top_or_index_eq_two σ).resolve_left fun ht => ?_
  exact harrisSignedExchange_not_mem D C hplace (ht ▸ Subgroup.mem_top _)

variable {J : Type} [Fintype J] (eI : (E →+* ℝ) ≃ J)

omit [NumberField E] [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A] [Fintype J] in
include hplace in
theorem harrisSinglePlace_reindex (i : J) : i = eI C.distinguished :=
  (eI.apply_symm_apply i).symm.trans (congrArg eI (hplace (eI.symm i)))

variable (wt : Fin 2 → ℤ) (hwt : Antitone wt)
  (ew : {i : J // i ≠ eI C.distinguished} → Fin 2 → ℕ)
  (cw : {i : J // i ≠ eI C.distinguished} → ℤ)

local notation "U" => HarrisUnitaryGroup 2 J (eI C.distinguished)
local notation "V" => HarrisCompactTensorSpace wt hwt ew
local notation "Ψ" => PiLp 2 (fun _ : Fin 2 => V)
local notation "r" => harrisSignedExchange D C hplace
local notation "η" => harrisNormOneUnitaryChart D C eI
local notation "T" =>
  harrisCompactTensorDiscreteSeries (m := 0) wt hwt (d := eI C.distinguished) ew cw
local notation "θ" => harrisUnitaryConj (harrisExchangeSimilitude
  (harrisSinglePlace_reindex D C hplace eI))
local notation "π" => (T).comp (η).toMulEquiv.toMonoidHom

/-- Induce the tensor discrete series on the multiplier-one subgroup across the
negative-multiplier coset. -/
def harrisSignedInducedAction : G₁ →* (Ψ →L[ℂ] Ψ) :=
  indexTwoInducedAction (π) (normOneUnitary_index_of_singlePlace D C hplace)
    (harrisSignedExchange_not_mem D C hplace)

local notation "R" => harrisSignedInducedAction D C hplace eI wt hwt ew cw

omit [Fintype J] in
private theorem harrisSignedChart_conj (g : H) (hg : r * g.val * r⁻¹ ∈ H) :
    η ⟨r * g.val * r⁻¹, hg⟩ = θ (η g) :=
  harrisNormOneUnitaryChart_exchange_conj D C eI (harrisSinglePlace_reindex D C hplace eI)
    r (harrisSignedExchange_matrix D C hplace) g hg

private theorem signedExchange_conj_mem (g : H) : r * g.val * r⁻¹ ∈ H :=
  (Subgroup.normal_of_index_eq_two (normOneUnitary_index_of_singlePlace D C hplace)).conj_mem
    g.val g.property r

set_option maxHeartbeats 600000 in
theorem harrisSignedInducedAction_of_unitary (g : H) (x : Ψ) :
    R g.val x = WithLp.toLp 2 ![T (η g) (x 0), T (θ (η g)) (x 1)] := by
  change indexTwoInducedOperator H (π) r g.val x = _
  have hg := signedExchange_conj_mem D C hplace g
  rw [indexTwoInducedOperator_of_mem (π) (harrisSignedExchange_not_mem D C hplace) g.property,
    subgroupExtendByZero_of_mem H (π) g.property, subgroupExtendByZero_of_mem H (π) hg]
  have he : π ⟨r * g.val * r⁻¹, hg⟩ = T (θ (η g)) :=
    congrArg (⇑(T)) (harrisSignedChart_conj D C hplace eI g hg)
  refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · simp only [PiLp.add_apply, indexTwoInclusionZero_apply_zero,
      indexTwoInclusionOne_apply_zero, add_zero]
    rfl
  · simp only [PiLp.add_apply, indexTwoInclusionZero_apply_one,
      indexTwoInclusionOne_apply_one, zero_add]
    exact congrArg (fun B : V →L[ℂ] V => B (x 1)) he

set_option maxHeartbeats 600000 in
theorem isContinuousRepresentation_harrisSignedInducedAction :
    IsContinuousRepresentation R := by
  let : Module.Finite ℚ A := D.finite_rat
  apply isContinuousRepresentation_indexTwoInducedAction (π)
    (normOneUnitary_index_of_singlePlace D C hplace)
    (harrisSignedExchange_not_mem D C hplace) (isOpen_normOneUnitary σ)
  change Continuous (fun p : H × V => T (η p.1) p.2)
  have hT : Continuous (fun p : U × V => T p.1 p.2) :=
    isContinuousRepresentation_harrisCompactTensorDiscreteSeries wt hwt ew cw
  have hη : Continuous (fun p : H × V => η p.1) := (η).continuous.comp continuous_fst
  have hpair : Continuous (fun p : H × V => (η p.1, p.2)) :=
    hη.prodMk (continuous_snd : Continuous (Prod.snd : H × V → V))
  exact Continuous.comp (f := fun p : H × V => (η p.1, p.2))
    (g := fun p : U × V => T p.1 p.2) hT hpair

theorem inner_harrisSignedInducedAction (g : G₁) (x y : Ψ) :
    ⟪R g x, R g y⟫_ℂ = ⟪x, y⟫_ℂ :=
  inner_indexTwoInducedOperator (π) (normOneUnitary_index_of_singlePlace D C hplace)
    (harrisSignedExchange_not_mem D C hplace)
    (fun h => inner_harrisCompactTensorDiscreteSeries wt hwt ew cw (η h)) g x y

theorem isTopologicallyIrreducible_harrisSignedInducedAction
    [CompleteSpace (HarrisBallDiscreteSeriesSpace wt hwt)] :
    IsTopologicallyIrreducible R := by
  apply isTopologicallyIrreducible_indexTwoInducedAction
  · exact fun g => inner_harrisCompactTensorDiscreteSeries wt hwt ew cw (η g)
  · have hirr := isTopologicallyIrreducible_harrisCompactTensorDiscreteSeries wt hwt ew cw
      (d := eI C.distinguished)
    refine ⟨hirr.1, fun S hS hstable => hirr.2 S hS ?_⟩
    intro g x hx
    obtain ⟨h, rfl⟩ := (η).surjective g
    exact hstable h x hx
  · intro B hB
    apply harrisCompactTensorDiscreteSeries_exchange_rigid wt hwt ew cw
      (harrisSinglePlace_reindex D C hplace eI) B
    intro g
    obtain ⟨h, rfl⟩ := (η).surjective g
    have hc := signedExchange_conj_mem D C hplace h
    have hcomm := hB h.val h.property
    rw [subgroupExtendByZero_of_mem H (π) h.property,
      subgroupExtendByZero_of_mem H (π) hc] at hcomm
    exact hcomm.trans (congrArg (fun a : U => T a * B)
      (harrisSignedChart_conj D C hplace eI _ hc))

set_option maxHeartbeats 600000 in
private theorem memLp_harrisSigned_subgroupExtendByZero (μ : Measure G₁) [μ.IsHaarMeasure]
    (x y : V) :
    MemLp (fun g : G₁ => ⟪x, subgroupExtendByZero H (π) g y⟫_ℂ) 2 μ := by
  let : Module.Finite ℚ A := D.finite_rat
  let : LocallyCompactSpace G₁ := locallyCompactSpace_normOne σ
  let : SecondCountableTopology G₁ := secondCountableTopology_normOne σ
  let : LocallyCompactSpace H := (isOpen_normOneUnitary σ).locallyCompactSpace
  let : SecondCountableTopology H := TopologicalSpace.Subtype.secondCountableTopology _
  let : μ.IsMulRightInvariant := isMulRightInvariant_normOne D C μ
  let : MeasurableSpace U := borel U
  let : BorelSpace U := ⟨rfl⟩
  let : SecondCountableTopology U := (η).toHomeomorph.symm.secondCountableTopology
  let : MeasurableMul₂ U := ⟨continuous_mul.measurable⟩
  let : MeasurableInv U := ⟨continuous_inv.measurable⟩
  let ν : Measure H := μ.comap (H).subtype
  let : ν.IsHaarMeasure := isHaarMeasure_comap_normOneUnitary σ μ
  let : ν.IsMulRightInvariant := Measure.IsMulRightInvariant.comap μ
    (f := (H).subtype) (isOpen_normOneUnitary σ).isOpenEmbedding_subtypeVal.measurableEmbedding
  let ν' : Measure U := ν.map (η)
  let : ν'.IsHaarMeasure := (η).isHaarMeasure_map ν
  let : ν'.IsMulRightInvariant := Langlands.QuotientIntegration.isMulRightInvariant_map (η) ν
  let : SigmaFinite ν' := (η).toHomeomorph.toMeasurableEquiv.sigmaFinite_map
  have h := ((η).toHomeomorph.toMeasurableEquiv.memLp_map_measure_iff).mp
    (memLp_harrisCompactTensorDiscreteSeries_coeff wt hwt ew cw ν' x y)
  let f : G₁ → ℂ := fun g => ⟪x, subgroupExtendByZero H (π) g y⟫_ℂ
  have hf : MemLp f 2 (μ.restrict H) := by
    apply (memLp_comap_normOneUnitary_iff σ μ).mp
    refine h.ae_eq (Filter.Eventually.of_forall fun g => ?_)
    change ⟪x, π g y⟫_ℂ = f g.val
    rw [show f g.val = ⟪x, subgroupExtendByZero H (π) g.val y⟫_ℂ from rfl,
      subgroupExtendByZero_of_mem H (π) g.property]
  have hz : (H : Set G₁).indicator f = f := by
    funext g
    by_cases hg : g ∈ H
    · exact Set.indicator_of_mem hg f
    · rw [Set.indicator_of_notMem hg]
      change 0 = ⟪x, subgroupExtendByZero H (π) g y⟫_ℂ
      rw [subgroupExtendByZero_of_not_mem H (π) hg]
      exact (inner_zero_right (𝕜 := ℂ) x).symm
  change MemLp f 2 μ
  rw [← hz]
  exact (memLp_indicator_iff_restrict
    (isOpen_normOneUnitary σ).measurableSet.nullMeasurableSet).mpr hf

set_option maxHeartbeats 600000 in
/-- The induced action has square-integrable coefficients for every Haar measure on the
norm-one group. -/
theorem memLp_harrisSignedInducedAction (μ : Measure G₁) [μ.IsHaarMeasure] (x y : Ψ) :
    MemLp (fun g : G₁ => ⟪x, R g y⟫_ℂ) 2 μ := by
  let : Module.Finite ℚ A := D.finite_rat
  let : μ.IsMulRightInvariant := isMulRightInvariant_normOne D C μ
  have h (a b : V) := memLp_harrisSigned_subgroupExtendByZero D C eI wt hwt ew cw μ a b
  have hl := (h (x 1) (y 0)).comp_measurePreserving (measurePreserving_mul_left μ r)
  have hr₀ := (h (x 0) (y 1)).comp_measurePreserving (measurePreserving_mul_right μ r⁻¹)
  have hr₁ := (h (x 1) (y 1)).comp_measurePreserving
    ((measurePreserving_mul_right μ r⁻¹).comp (measurePreserving_mul_left μ r))
  refine (((h (x 0) (y 0)).add hr₀).add (hl.add hr₁)).ae_eq
    (Filter.Eventually.of_forall fun g => ?_)
  change _ = ⟪x, indexTwoInducedOperator H (π) r g y⟫_ℂ
  rw [PiLp.inner_apply, Fin.sum_univ_two, indexTwoInducedOperator_apply_zero,
    indexTwoInducedOperator_apply_one, inner_add_right, inner_add_right]
  rfl

end Langlands.Shimura.KottwitzReal
