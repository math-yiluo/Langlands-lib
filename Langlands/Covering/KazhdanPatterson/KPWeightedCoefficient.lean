import Langlands.Covering.KazhdanPatterson.KPDiscriminantSchwartz
import Langlands.Covering.KazhdanPatterson.KPCoefficientDecay
import Langlands.Covering.KazhdanPatterson.KPDeterminantWindow
import Langlands.BaseChange.CharacterDiscriminantCentralTranslation

/-! # Weighted absolute convergence of coefficients on the cover -/

noncomputable section

namespace Langlands.KazhdanPatterson

open BaseChange JacquetLanglands MeasureTheory HarishChandraSchwartz
open NormalizedTwoCocycle.Extension (projection projection_surjective inl)

attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {r n : ℕ}

local notation "B" => GeneralLinear r F
local notation "w" => determinantOrder F r

/-- A scalar moves any determinant order slice into the standard window. -/
theorem integrableOn_kpDiscriminantNorm_slice (hr : 0 < r)
    [MeasurableSpace B] [BorelSpace B] (μ : Measure B) [μ.IsHaarMeasure]
    {f : B → ℂ} (hf : f ∈ schwartzSubmodule (minorSphericalWeight F r) (matrixHeight F r))
    (t : ℤ) : IntegrableOn (kpDiscriminantNorm f) {g | (w g).toAdd = t} μ := by
  obtain ⟨a, ha⟩ := Plancherel.fieldOrderUnits_surjective F (Multiplicative.ofAdd (t / r))
  let z : Subgroup.center B := GeneralLinear.scalarToCenter a
  rw [← (measurePreserving_mul_left μ (z : B)).integrableOn_comp_preimage
    (measurableEmbedding_mulLeft (z : B))]
  have he : kpDiscriminantNorm f ∘ ((z : B) * ·) =
      kpDiscriminantNorm (translate 1 (z : B)⁻¹ f) := by
    ext g
    simp only [Function.comp_apply, kpDiscriminantNorm, kpWeylDiscriminantFactor,
      weylDiscriminant_center_mul, HarishChandraSchwartz.translate_apply, inv_inv, mul_one]
  rw [he]
  have hw := translationWeights (F := F) (n := r)
  refine (integrableOn_kpDiscriminantNorm hr μ (hw.translate_mem_schwartzSubmodule _ _ hf)).mono_set ?_
  intro g hg
  change (w (GeneralLinear.scalar a * g)).toAdd = t at hg
  rw [determinantOrder_scalar_mul, ha, toAdd_ofAdd] at hg
  have hr' : (0 : ℤ) < r := by exact_mod_cast hr
  have he' : (w g).toAdd = t % r := by linarith [Int.emod_add_mul_ediv t (r : ℤ)]
  change (w g).toAdd ∈ Set.Ico (0 : ℤ) (0 + r)
  rw [he', zero_add]
  exact ⟨Int.emod_nonneg _ hr'.ne', Int.emod_lt_of_pos _ hr'⟩

omit [CharZero F] in
theorem determinantNorm_eq_of_order_eq {x y : B} (h : (w x).toAdd = (w y).toAdd) :
    determinantNorm F r x = determinantNorm F r y := by
  apply Units.ext
  apply NNReal.eq
  change ((Plancherel.fieldNormUnits F (GeneralLinear.determinant x) : NNReal) : ℝ) =
    ((Plancherel.fieldNormUnits F (GeneralLinear.determinant y) : NNReal) : ℝ)
  rw [Plancherel.fieldNormUnits_zpow, Plancherel.fieldNormUnits_zpow]
  exact congrArg (fun t : ℤ => (LocalField.residueCardinality F : ℝ) ^ (-t)) h

variable (G : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)) (D : LocalSplitData (projection G))
  {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ G.Extension V)

local notation "E" => G.Extension
local notation "Q" => E ⧸ Subgroup.center E

omit [CharZero F] in
theorem kpDeterminantOrder_toAdd_eq (x : E) :
    (kpDeterminantOrder G x).toAdd = (w (projection G x)).toAdd := by
  change _ = (Plancherel.fieldOrderUnits F (GeneralLinear.determinant (projection G x))).toAdd
  rw [Plancherel.fieldOrderUnits_toAdd]
  rfl

/-- Absolute value of a coefficient divided by the Weyl factor of its projection. -/
def kpWeightedCoefficient (v : V) (ℓ : Module.Dual ℂ V) (x : E) : ℝ :=
  (kpWeylDiscriminantFactor (projection G x))⁻¹ * ‖ℓ (π x v)‖

set_option maxHeartbeats 1300000 in
theorem integrableOn_kpWeightedCoefficient (hr : 0 < r) (hn : (n : F) ≠ 0)
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    (hgen : ∀ a u, π (inl G a) u = (ε.val a : ℂ) • u) :
    letI := D.topology
    haveI := D.isTopologicalGroup
    letI : MeasurableSpace Q := borel Q
    haveI : BorelSpace Q := ⟨rfl⟩
    letI : MeasurableSpace E := borel E
    haveI : BorelSpace E := ⟨rfl⟩
    ∀ (μ : Measure Q) [μ.IsHaarMeasure], IsSquareIntegrableModCenter π μ →
    ∀ (ν : Measure E) [ν.IsHaarMeasure] (v : V) (ℓ : SmoothDual π),
      IntegrableOn (kpWeightedCoefficient G π v ℓ.val) (kpDeterminantWindow G) ν := by
  let := D.topology
  have := D.isTopologicalGroup
  let : MeasurableSpace Q := borel Q
  have : BorelSpace Q := ⟨rfl⟩
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  intro μ _ hπ ν _ v ℓ
  have hdec : HasRapidlyDecreasingCoefficientsOn (minorSphericalWeight F r ∘ projection G)
      (matrixHeight F r ∘ projection G) ((determinantNorm F r).ker.comap (projection G)) π := by
    cases r with
    | zero => omega
    | succ m => exact hasRapidlyDecreasingCoefficientsOn_kp G D hn μ (SmoothRep.of π hπ.1.1) hπ
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := D.t2Space
  have := D.locallyCompactSpace
  let : MeasurableSpace B := borel B
  have : BorelSpace B := ⟨rfl⟩
  have hP := D.continuous_projection.measurable
  have : (ν.map (projection G)).IsHaarMeasure := Measure.isHaarMeasure_map ν (projection G) D.continuous_projection
    (projection_surjective G) (isProperMap_iff_tendsto_cocompact.mp (isProperMap_projection G D hn)).2
  let S (t : ℤ) := {g : B | (w g).toAdd = t}
  have hslice (t : ℤ) : IntegrableOn (kpWeightedCoefficient G π v ℓ.val) ((projection G) ⁻¹' S t) ν := by
    by_cases h : (S t).Nonempty
    swap
    · rw [Set.not_nonempty_iff_eq_empty.mp h, Set.preimage_empty]
      exact integrableOn_empty
    obtain ⟨y, hy⟩ := h
    obtain ⟨f, hfc, hf, he⟩ := exists_kpCoefficientNorm_schwartz G D π ε hn hgen hπ.1 hdec v ℓ y
    have hi := integrableOn_kpDiscriminantNorm_slice hr (ν.map (projection G)) hf t
    have hm : MeasurableSet (S t) := (measurableSet_singleton t).preimage
      (continuous_determinantOrder_toAdd F r).measurable
    change Integrable (kpDiscriminantNorm f) ((ν.map (projection G)).restrict (S t)) at hi
    rw [Measure.restrict_map hP hm] at hi
    have hi' := (integrable_map_measure hi.aestronglyMeasurable hP.aemeasurable).mp hi
    refine hi'.congr (Filter.eventuallyEq_of_mem (ae_restrict_mem (hm.preimage hP)) fun x hx => ?_)
    change (w (projection G x)).toAdd = t at hx
    change (w y).toAdd = t at hy
    simp only [Function.comp_apply, kpDiscriminantNorm, kpWeightedCoefficient,
      he _ (determinantNorm_eq_of_order_eq (hx.trans hy.symm)),
      kpCoefficientNorm_projection G π ε hn hgen, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  let R := Finset.Ico (0 : ℤ) (0 + ((r * n : ℕ) : ℤ))
  have hi : IntegrableOn (kpWeightedCoefficient G π v ℓ.val)
      (⋃ t ∈ R, (projection G) ⁻¹' S t) ν := integrableOn_finset_iUnion.mpr fun t _ => hslice t
  refine hi.mono_set ?_
  intro x hx
  change 0 ≤ (kpDeterminantOrder G x).toAdd ∧
    (kpDeterminantOrder G x).toAdd < 0 + ((r * n : ℕ) : ℤ) at hx
  rw [kpDeterminantOrder_toAdd_eq] at hx
  exact Set.mem_iUnion₂.mpr ⟨(w (projection G x)).toAdd, Finset.mem_Ico.mpr hx, rfl⟩

end Langlands.KazhdanPatterson
