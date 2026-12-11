import Langlands.Representation.RealReductive.RhoCoverHaar
import Langlands.Representation.RealReductive.RhoCoverProduct
import Langlands.Representation.RealReductive.SplitComponentWeightCharacters
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-! # Integrability from Schwartz decay on the Cartan cover -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.RealReductiveGroup

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal

open private exists_cartanSubgroupPolarMul from
  Langlands.Representation.RealReductive.RhoCoverProduct

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}

/-- Inverse powers of one plus the Cartan length are integrable above the dimension
of the split factor. -/
theorem integrable_cartanLength_rpow (hR : R.IsConnectedRealPoints)
    (h𝔥 : R.IsThetaStableCartan 𝔥) (μ : Measure (R.cartanSubgroup 𝔥)) [μ.IsHaarMeasure]
    {r : ℝ} (hr : (Module.finrank ℝ (R.cartanSplitSubspace 𝔥) : ℝ) < r) :
    Integrable (fun h : R.cartanSubgroup 𝔥 => (1 + R.cartanLength ((h : R.zeroGroup) : G)) ^ (-r)) μ := by
  let core := traceInnerProductCore R.dagger R.dagger_isPositive
  let n := core.toNormedAddCommGroup
  let ns : @NormedSpace ℝ 𝔸 _ n.toSeminormedAddCommGroup := InnerProductSpace.Core.toNormedSpace
  have ht : (inferInstance : TopologicalSpace 𝔸) = n.toMetricSpace.toUniformSpace.toTopologicalSpace :=
    (eq_moduleTopology ℝ 𝔸).trans
      (@topologicalSpace_eq_moduleTopology_of_normed 𝔸 n ns inferInstance).symm
  let : NormedAddCommGroup 𝔸 :=
    { n with toMetricSpace := n.toMetricSpace.replaceTopology ht }
  let : NormedSpace ℝ 𝔸 := { norm_smul_le := ns.norm_smul_le }
  let V := R.cartanSplitSubspace 𝔥
  let C := R.cartanCompactPart 𝔥
  let : T2Space G := R.t2Space
  let : SecondCountableTopology R.zeroGroup := R.secondCountableTopology_zeroGroup
  let : LocallyCompactSpace R.zeroGroup := R.locallyCompactSpace_zeroGroup
  let : BorelSpace R.zeroGroup := inferInstance
  let : SecondCountableTopology (R.cartanSubgroup 𝔥) := TopologicalSpace.Subtype.secondCountableTopology _
  let : LocallyCompactSpace (R.cartanSubgroup 𝔥) := (R.isClosed_cartanSubgroup 𝔥).locallyCompactSpace
  let : CompactSpace C := isCompact_iff_compactSpace.mp (R.isCompact_cartanCompactPart 𝔥)
  let : MeasurableSpace V := borel V
  let : BorelSpace V := ⟨rfl⟩
  let : MeasurableSpace (Multiplicative V) := borel (Multiplicative V)
  let : BorelSpace (Multiplicative V) := ⟨rfl⟩
  let : ProperSpace V := FiniteDimensional.proper ℝ V
  let μV : Measure V := addHaar
  let μV' : Measure (Multiplicative V) := μV
  let : μV'.IsHaarMeasure :=
    { toIsFiniteMeasureOnCompacts := (inferInstance : IsFiniteMeasureOnCompacts μV)
      toIsOpenPosMeasure := (inferInstance : IsOpenPosMeasure μV)
      map_mul_left_eq_self g := (IsAddLeftInvariant.map_add_left_eq_self (μ := μV) g.toAdd) }
  let μC : Measure C := haar
  let μP := μC.prod μV'
  obtain ⟨e, he⟩ := exists_cartanSubgroupPolarMul hR h𝔥
  have hNorm (t : C) (X : V) :
      ‖X‖ = Real.sqrt 2 * R.cartanLength ((e (t, Multiplicative.ofAdd X) : R.zeroGroup) : G) := by
    let k : R.maximalCompact := ⟨((t : R.zeroGroup) : G), t.2.2⟩
    let Y : R.pSpace := ⟨(X : R.lieAlgebra), X.2.2.1⟩
    rw [he, ← R.cartanMap_apply k Y, R.cartanLength_cartanMap]
    change Real.sqrt (involutionTraceForm R.dagger (X : R.lieAlgebra) (X : R.lieAlgebra)) =
      Real.sqrt 2 * Real.sqrt (regularTrace 𝔸 (R.dagger (X : R.lieAlgebra) * (X : R.lieAlgebra)))
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), involutionTraceForm_apply, R.mem_pSpace.mp X.2.2.1]
    congr 1
    ring
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hLength (t : C) (X : V) :
      R.cartanLength ((e (t, Multiplicative.ofAdd X) : R.zeroGroup) : G) =
        ‖(Real.sqrt 2)⁻¹ • X‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le), hNorm, ← mul_assoc,
      inv_mul_cancel₀ hs.ne', one_mul]
  let L (h : R.cartanSubgroup 𝔥) : ℝ := (1 + R.cartanLength ((h : R.zeroGroup) : G)) ^ (-r)
  have hV : Integrable (fun X : V => (1 + ‖X‖) ^ (-r)) μV := integrable_one_add_norm hr
  have hV' := hV.comp_smul (inv_ne_zero hs.ne')
  have hP : Integrable (L ∘ e) μP := by
    have hProd : Integrable
        (fun y : C × Multiplicative V => (1 + ‖(Real.sqrt 2)⁻¹ • y.2.toAdd‖) ^ (-r)) μP :=
      (show Integrable (fun X : Multiplicative V => (1 + ‖(Real.sqrt 2)⁻¹ • X.toAdd‖) ^ (-r))
        μV' from hV').comp_snd μC
    refine hProd.congr (Filter.Eventually.of_forall fun y => ?_)
    simp only [Function.comp_apply, L]
    rw [← hLength y.1 y.2.toAdd, ofAdd_toAdd]
  have hMap : Integrable L (Measure.map e μP) :=
    (integrable_map_equiv e.toHomeomorph.toMeasurableEquiv L).mpr hP
  let : (Measure.map e μP).IsHaarMeasure := e.isHaarMeasure_map μP
  rw [isMulLeftInvariant_eq_smul μ (Measure.map e μP)]
  exact hMap.smul_measure ENNReal.coe_ne_top

/-- A continuous invariant integral with finite Schwartz seminorms for the empty
word is integrable against every Haar measure on its ρ-cover. -/
theorem integrable_of_rhoCoverSchwartzSeminorm (hR : R.IsConnectedRealPoints)
    (h𝔥 : R.IsThetaStableCartan 𝔥) (Φ : Finset (𝔥 →ₗ[ℝ] ℂ))
    (F : R.rhoCover 𝔥 Φ → ℂ) (hF : Continuous F)
    (hDecay : ∀ r : ℝ, 0 ≤ r → R.rhoCoverSchwartzSeminorm 𝔥 Φ univ [] r F < ⊤) :
    letI : MeasurableSpace (R.rhoCover 𝔥 Φ) := borel _
    letI : BorelSpace (R.rhoCover 𝔥 Φ) := ⟨rfl⟩
    ∀ (μ : Measure (R.rhoCover 𝔥 Φ)) [μ.IsHaarMeasure], Integrable F μ := by
  let : MeasurableSpace (R.rhoCover 𝔥 Φ) := borel _
  let : BorelSpace (R.rhoCover 𝔥 Φ) := ⟨rfl⟩
  intro μ _
  let r : ℝ := Module.finrank ℝ (R.cartanSplitSubspace 𝔥) + 1
  have hr : (Module.finrank ℝ (R.cartanSplitSubspace 𝔥) : ℝ) < r := by dsimp [r]; linarith
  let bound := R.rhoCoverSchwartzSeminorm 𝔥 Φ univ [] r F
  have hfin : bound < ⊤ := hDecay r ((Nat.cast_nonneg _).trans hr.le)
  let π := R.rhoCoverProjection 𝔥 Φ
  let μH := Measure.map π μ
  let : μH.IsHaarMeasure := isHaarMeasure_map_rhoCoverProjection Φ μ
  let L (h : R.cartanSubgroup 𝔥) : ℝ := (1 + R.cartanLength ((h : R.zeroGroup) : G)) ^ (-r)
  have hLH : Integrable L μH := integrable_cartanLength_rpow hR h𝔥 μH hr
  have hp : MeasurePreserving π μ μH := ⟨(continuous_rhoCoverProjection Φ).measurable, rfl⟩
  refine ((hp.integrable_comp_of_integrable hLH).const_mul bound.toReal).mono'
    hF.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  let a := 1 + R.cartanLength (((π x : R.cartanSubgroup 𝔥) : R.zeroGroup) : G)
  have ha : 0 < a := by dsimp [a]; linarith [R.cartanLength_nonneg (((π x : R.cartanSubgroup 𝔥) : R.zeroGroup) : G)]
  have hle : ENNReal.ofReal (a ^ r * ‖F x‖) ≤ bound := by
    exact le_iSup_of_le x (le_iSup_of_le (mem_univ x) le_rfl)
  have hle' := ENNReal.toReal_mono hfin.ne hle
  rw [ENNReal.toReal_ofReal (by positivity)] at hle'
  change ‖F x‖ ≤ bound.toReal * a ^ (-r)
  rw [Real.rpow_neg ha.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos ha r), mul_comm]
  exact hle'

end Langlands.RealReductive.RealReductiveGroup
