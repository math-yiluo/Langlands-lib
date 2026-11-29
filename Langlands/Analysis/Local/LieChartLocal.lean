import Langlands.Analysis.Local.LieChartMaps
import Langlands.Analysis.Local.WeylChartLocal

/-! # The local pushforward of the Lie orbit map -/

set_option linter.unusedSectionVars false

noncomputable section

namespace Langlands.Analysis.WeylChart

open Metric Set Topology MeasureTheory Measure Langlands.QuotientIntegration
open scoped NNReal ENNReal

universe u v

section Invariant

/-- A measure fixed by a measurable equivalence restricts to images as the pushforward of the
restriction. -/
theorem restrict_image_eq_map_restrict {X : Type*} [MeasurableSpace X] (e : X ≃ᵐ X)
    (μ : Measure X) (he : μ.map e = μ) (s : Set X) :
    μ.restrict (e '' s) = (μ.restrict s).map e := by
  have h := e.measurableEmbedding.restrict_map μ (e '' s)
  rw [he, preimage_image_eq _ e.injective] at h
  exact h

end Invariant

variable {F : Type u} [NontriviallyNormedField F] [CompleteSpace F] [IsUltrametricDist F]
  [ProperSpace F]
  {R : Type v} [NormedRing R] [NormedAlgebra F R] [FiniteDimensional F R] [CompleteSpace R]
  [IsUltrametricDist R] [MeasurableSpace R] [BorelSpace R]
  [MeasurableSpace Rˣ] [BorelSpace Rˣ]

section Conjugation

/-- Conjugation `x ↦ g⁻¹ x g` by a unit, as a homeomorphism of the ring. -/
def unitConj (g : Rˣ) : R ≃ₜ R where
  toFun x := ((g⁻¹ : Rˣ) : R) * x * g
  invFun x := (g : R) * x * ((g⁻¹ : Rˣ) : R)
  left_inv x := by simp [mul_assoc]
  right_inv x := by simp [mul_assoc]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp] theorem unitConj_apply (g : Rˣ) (x : R) :
    unitConj g x = ((g⁻¹ : Rˣ) : R) * x * g := rfl

end Conjugation

section QuotientTopology

theorem isClosed_torusGroup (γ : Rˣ) : IsClosed ((torusGroup γ : Subgroup Rˣ) : Set Rˣ) := by
  have hset : ((torusGroup γ : Subgroup Rˣ) : Set Rˣ) = {u | u * γ = γ * u} := by
    ext u
    change u ∈ torusGroup γ ↔ _
    rw [Subgroup.mem_centralizer_singleton_iff]
    exact Iff.rfl
  rw [hset]
  exact isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)

theorem torusQuotient_t2Space (γ : Rˣ) : T2Space (LeftQuotient (torusGroup γ)) :=
  leftQuotient_t2Space _ (isClosed_torusGroup γ)

end QuotientTopology

section CosetRestrict

variable {γ : Rˣ} (hγ : IsRegularPosition F γ) {r : ℝ} (hr : IsSmallRadius hγ r)
  [MeasurableSpace (LeftQuotient (torusGroup γ))] [BorelSpace (LeftQuotient (torusGroup γ))]
  (hbij : BijOn (productMap (F := F) γ) (closedBall 0 r) (coordCLE hγ '' closedBall 0 r))
  (hpush : ((coordHaar γ).restrict (closedBall 0 r)).map (productMap (F := F) γ) =
    ((coordHaar γ).map (coordCLE hγ)).restrict (coordCLE hγ '' closedBall 0 r))
include hr hbij hpush

/-- On every smaller closed ball, a compatible quotient measure is the same constant multiple
of the image of additive Haar measure as on the admissible ball. -/
theorem restrict_image_cosetChart_of_le (μ : Measure Rˣ) [μ.IsHaarMeasure]
    [μ.IsMulRightInvariant] (μT : Measure (torusGroup γ)) [μT.IsHaarMeasure]
    [μT.IsMulRightInvariant] (ν : Measure (LeftQuotient (torusGroup γ)))
    (hν : IsCompatible (torusGroup γ) μ μT ν) {ρ : ℝ} (hρ : ρ ≤ r) :
    ν.restrict (cosetChart (F := F) γ '' closedBall 0 ρ) = cosetConst hγ hr μ μT •
      ((addHaar : Measure (LinearMap.range (defect F γ))).restrict (closedBall 0 ρ)).map
        (cosetChart (F := F) γ) := by
  have := torusQuotient_t2Space γ
  have hsub : closedBall (0 : LinearMap.range (defect F γ)) ρ ⊆ closedBall 0 r :=
    closedBall_subset_closedBall hρ
  have hmeas : MeasurableSet (cosetChart (F := F) γ '' closedBall 0 ρ) :=
    (isCompact_image_cosetChart hγ hr hbij (isCompact_closedBall _ _) hsub).isClosed.measurableSet
  rw [← Measure.restrict_restrict_of_subset (image_mono hsub),
    restrict_image_cosetChart hγ hr hbij hpush μ μT ν hν, Measure.restrict_smul,
    Measure.restrict_map (measurable_cosetChart γ) hmeas,
    Measure.restrict_restrict ((measurable_cosetChart γ) hmeas)]
  congr 3
  ext y
  constructor
  · rintro ⟨⟨y', hy', hyy'⟩, hyr⟩
    rwa [← cosetChart_injOn hγ hr hbij (hsub hy') hyr hyy']
  · intro hy
    exact ⟨⟨y, hy, rfl⟩, hsub hy⟩

theorem cosetConst_ne_zero (μ : Measure Rˣ) [μ.IsHaarMeasure] (μT : Measure (torusGroup γ))
    [μT.IsHaarMeasure] : cosetConst hγ hr μ μT ≠ 0 :=
  mul_ne_zero (mul_ne_zero (identityConst_ne_zero hγ hr μ)
      (measure_closedBall_pos _ _ hr.pos).ne')
    (ENNReal.inv_ne_zero.2 (isCompact_torusBall hγ hr).measure_ne_top)

theorem cosetConst_ne_top (μ : Measure Rˣ) [μ.IsHaarMeasure] (μT : Measure (torusGroup γ))
    [μT.IsHaarMeasure] : cosetConst hγ hr μ μT ≠ ⊤ :=
  ENNReal.mul_ne_top (ENNReal.mul_ne_top (identityConst_ne_top hγ hr μ)
      (isCompact_closedBall _ _).measure_ne_top)
    (ENNReal.inv_ne_top.2
      ((isOpen_torusBall hγ hr).measure_pos μT ⟨1, (torusBall hγ hr).one_mem⟩).ne')

end CosetRestrict

section LieCoord

/-- Coordinates `(y, s) ↦ (T (1 + y)⁻¹ g₀, y₀ + s)` of the source of the Lie orbit map near the
point `(T g₀, y₀)`. -/
def lieCoord (γ g₀ : Rˣ) (y₀ : centralizerAlg F γ) (x : Coord F γ) :
    LeftQuotient (torusGroup γ) × centralizerAlg F γ :=
  (rightTranslate (torusGroup γ) g₀ (cosetChart γ x.1), y₀ + x.2)

theorem lieCoord_zero (γ g₀ : Rˣ) (y₀ : centralizerAlg F γ) :
    lieCoord (F := F) γ g₀ y₀ 0 = (leftQuotientMap (torusGroup γ) g₀, y₀) := by
  simp [lieCoord, cosetChart_zero]

theorem measurable_lieCoord (γ g₀ : Rˣ) (y₀ : centralizerAlg F γ)
    [MeasurableSpace (LeftQuotient (torusGroup γ))] [BorelSpace (LeftQuotient (torusGroup γ))] :
    Measurable (lieCoord (F := F) γ g₀ y₀) :=
  (((rightTranslate (torusGroup γ) g₀).continuous.measurable.comp
    (measurable_cosetChart γ)).comp measurable_fst).prodMk
    ((measurable_const_add y₀).comp measurable_snd)

theorem image_lieCoord_closedBall (γ g₀ : Rˣ) (y₀ : centralizerAlg F γ) (r : ℝ) :
    lieCoord (F := F) γ g₀ y₀ '' closedBall 0 r =
      (rightTranslate (torusGroup γ) g₀ '' (cosetChart (F := F) γ '' closedBall 0 r)) ×ˢ
        ((y₀ + ·) '' closedBall 0 r) := by
  have hB : closedBall (0 : Coord F γ) r =
      closedBall (0 : LinearMap.range (defect F γ)) r ×ˢ
        closedBall (0 : centralizerAlg F γ) r := (closedBall_prod_same _ _ _).symm
  rw [hB, image_image, prod_image_image_eq]
  rfl

variable {γ : Rˣ} (hγ : IsRegularPosition F γ) {r : ℝ} (hr : IsSmallRadius hγ r)

include hr in
theorem continuousOn_lieCoord (g₀ : Rˣ) (y₀ : centralizerAlg F γ) :
    ContinuousOn (lieCoord (F := F) γ g₀ y₀) (closedBall 0 r) := by
  have h1 : ContinuousOn (fun x : Coord F γ =>
      rightTranslate (torusGroup γ) g₀ (cosetChart (F := F) γ x.1)) (closedBall 0 r) :=
    (rightTranslate (torusGroup γ) g₀).continuous.comp_continuousOn
      ((continuousOn_cosetChart hγ hr).comp continuous_fst.continuousOn fun x hx =>
        mem_closedBall_zero_iff.2 ((norm_fst_le x).trans (mem_closedBall_zero_iff.1 hx)))
  have h2 : Continuous fun x : Coord F γ => y₀ + x.2 := continuous_const.add continuous_snd
  exact h1.prodMk h2.continuousOn

include hr in
theorem continuousOn_lieChart (y₀ : R) :
    ContinuousOn (lieChart (F := F) γ y₀) (closedBall 0 r) := by
  intro x hx
  have hx1 : ‖x.1‖ ≤ r := (norm_fst_le x).trans (by simpa using hx)
  obtain ⟨u, hu⟩ := isUnit_one_add_transverse hγ hr hx1
  have hfun : lieChart (F := F) γ y₀ = fun x : Coord F γ =>
      (1 + (x.1 : R)) * (y₀ + (x.2 : R)) * Ring.inverse (1 + (x.1 : R)) := rfl
  rw [hfun]
  have hQ : Continuous fun x : Coord F γ => 1 + (x.1 : R) := by fun_prop
  have hP : Continuous fun x : Coord F γ => y₀ + (x.2 : R) := by fun_prop
  have hinv : ContinuousAt (fun x : Coord F γ => Ring.inverse (1 + (x.1 : R))) x := by
    refine ContinuousAt.comp (g := (Ring.inverse : R → R))
      (f := fun x : Coord F γ => 1 + (x.1 : R)) ?_ hQ.continuousAt
    rw [← hu]
    exact NormedRing.inverse_continuousAt u
  exact ((hQ.continuousAt.mul hP.continuousAt).mul hinv).continuousWithinAt

variable (hcomm : ∀ a b : centralizerAlg F γ, a * b = b * a)

theorem continuous_lieOrbitMap : Continuous (lieOrbitMap hcomm) := by
  have hq := (leftQuotient_isOpenQuotientMap (torusGroup γ)).prodMap
    (IsOpenQuotientMap.id (X := centralizerAlg F γ))
  apply hq.continuous_comp_iff.mp
  change Continuous (fun p : Rˣ × centralizerAlg F γ =>
    ((p.1⁻¹ : Rˣ) : R) * (p.2 : R) * (p.1 : R))
  exact ((Units.continuous_val.comp continuous_fst.inv).mul
    (continuous_subtype_val.comp continuous_snd)).mul (Units.continuous_val.comp continuous_fst)

include hr in
theorem lieOrbitMap_lieCoord (g₀ : Rˣ) (y₀ : centralizerAlg F γ) {x : Coord F γ}
    (hx : x ∈ closedBall 0 r) :
    lieOrbitMap hcomm (lieCoord γ g₀ y₀ x) = unitConj g₀ (lieChart γ (y₀ : R) x) := by
  have hx1 : ‖x.1‖ ≤ r := (norm_fst_le x).trans (by simpa using hx)
  have hu1 := isUnit_one_add_transverse hγ hr hx1
  have h1 : lieOrbitMap hcomm (cosetChart γ x.1, y₀ + x.2) = lieChart γ (y₀ : R) x := by
    rw [show cosetChart (F := F) γ x.1 =
        leftQuotientMap (torusGroup γ) (unitOf (1 + (x.1 : R)))⁻¹ from rfl, lieOrbitMap_mk,
      inv_inv, lieChart,
      show Ring.inverse (1 + (x.1 : R)) = (((unitOf (1 + (x.1 : R)))⁻¹ : Rˣ) : R) by
        rw [← Ring.inverse_unit, val_unitOf hu1], val_unitOf hu1, Subalgebra.coe_add]
  change lieOrbitMap hcomm (rightTranslate (torusGroup γ) g₀ (cosetChart γ x.1, y₀ + x.2).1,
    (cosetChart γ x.1, y₀ + x.2).2) = _
  rw [lieOrbitMap_rightTranslate, h1, unitConj_apply]

end LieCoord

section Derivative

/-- The Haar scaling of the derivative of the Lie chart is that of the transverse commutator. -/
theorem map_lieDerivative {γ : Rˣ} (hγ : IsRegularPosition F γ) {y₀ : R}
    (hy₀ : y₀ ∈ centralizerAlg F γ) (hreg : IsTransverselyRegular hy₀) {c : ℝ≥0∞}
    (hc : (addHaar : Measure (LinearMap.range (defect F γ))).map (transverseAd hy₀) =
      c • addHaar) :
    (coordHaar γ).map (lieDerivative hγ hy₀ hreg) = c • ringHaar hγ := by
  have hfac : (lieDerivative hγ hy₀ hreg : Coord F γ → R) =
      coordCLE hγ ∘ Prod.map (transverseAd hy₀) id := by
    funext x
    rfl
  have hA : Measurable (transverseAd hy₀) :=
    (LinearMap.continuous_of_finiteDimensional _).measurable
  rw [hfac, ← Measure.map_map (coordCLE hγ).continuous.measurable (hA.prodMap measurable_id),
    coordHaar, ← Measure.map_prod_map _ _ hA measurable_id, hc, Measure.map_id,
    Measure.prod_smul_left, Measure.map_smul _ (coordCLE hγ).continuous.measurable.aemeasurable,
    ringHaar, coordHaar]

end Derivative

section Pushforward

variable {γ : Rˣ} (hγ : IsRegularPosition F γ) (hcomm : ∀ a b : centralizerAlg F γ, a * b = b * a)
  {r : ℝ} (hr : IsSmallRadius hγ r)
  [MeasurableSpace (LeftQuotient (torusGroup γ))] [BorelSpace (LeftQuotient (torusGroup γ))]
  (hbij : BijOn (productMap (F := F) γ) (closedBall 0 r) (coordCLE hγ '' closedBall 0 r))
  (hpush : ((coordHaar γ).restrict (closedBall 0 r)).map (productMap (F := F) γ) =
    ((coordHaar γ).map (coordCLE hγ)).restrict (coordCLE hγ '' closedBall 0 r))

include hr hbij hpush in
/-- On a Lie coordinate ball, the product of a compatible quotient measure and additive Haar
measure on the centralizer is the coset constant times the image of coordinate Haar measure. -/
theorem restrict_image_lieCoord (μ : Measure Rˣ) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (μT : Measure (torusGroup γ)) [μT.IsHaarMeasure] [μT.IsMulRightInvariant]
    (ν : Measure (LeftQuotient (torusGroup γ))) (hν : IsCompatible (torusGroup γ) μ μT ν)
    [SigmaFinite ν] (g₀ : Rˣ) (y₀ : centralizerAlg F γ) {ρ : ℝ} (hρ : ρ ≤ r) :
    (ν.prod (addHaar : Measure (centralizerAlg F γ))).restrict
        (lieCoord γ g₀ y₀ '' closedBall 0 ρ) =
      cosetConst hγ hr μ μT • ((coordHaar γ).restrict (closedBall 0 ρ)).map
        (lieCoord γ g₀ y₀) := by
  have hrt : ν.map (rightTranslate (torusGroup γ) g₀).toMeasurableEquiv = ν :=
    (hν.right_invariant g₀).map_eq
  have hrtE := restrict_image_eq_map_restrict (rightTranslate (torusGroup γ) g₀).toMeasurableEquiv
    ν hrt (cosetChart (F := F) γ '' closedBall 0 ρ)
  have hadd := restrict_image_eq_map_restrict (MeasurableEquiv.addLeft y₀)
    (addHaar : Measure (centralizerAlg F γ)) (map_add_left_eq_self _ y₀) (closedBall 0 ρ)
  rw [image_lieCoord_closedBall, ← Measure.prod_restrict]
  change (ν.restrict ((rightTranslate (torusGroup γ) g₀).toMeasurableEquiv ''
      (cosetChart (F := F) γ '' closedBall 0 ρ))).prod
      ((addHaar : Measure (centralizerAlg F γ)).restrict
        (MeasurableEquiv.addLeft y₀ '' closedBall 0 ρ)) = _
  rw [hrtE, hadd, restrict_image_cosetChart_of_le hγ hr hbij hpush μ μT ν hν hρ,
    Measure.map_smul _ (rightTranslate (torusGroup γ) g₀).toMeasurableEquiv.measurable.aemeasurable,
    Measure.map_map
      (rightTranslate (torusGroup γ) g₀).toMeasurableEquiv.measurable
      (measurable_cosetChart γ), Measure.prod_smul_left,
    Measure.map_prod_map _ _ ((rightTranslate (torusGroup γ) g₀).toMeasurableEquiv.measurable.comp
      (measurable_cosetChart γ)) (MeasurableEquiv.addLeft y₀).measurable,
    Measure.prod_restrict, closedBall_prod_same]
  rfl

include hr hbij hpush in
/-- On a Lie coordinate ball, the Lie orbit map pushes the product measure to a constant multiple
of a conjugation-invariant additive Haar measure on the image. -/
theorem map_restrict_image_lieCoord (μ : Measure Rˣ) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (μT : Measure (torusGroup γ)) [μT.IsHaarMeasure] [μT.IsMulRightInvariant]
    (ν : Measure (LeftQuotient (torusGroup γ))) (hν : IsCompatible (torusGroup γ) μ μT ν)
    [SigmaFinite ν] (μR : Measure R) {K₁ : ℝ≥0∞} (hring : ringHaar hγ = K₁ • μR)
    (hconj : ∀ g : Rˣ, μR.map (unitConj g) = μR)
    (g₀ : Rˣ) (y₀ : centralizerAlg F γ) (hreg : IsTransverselyRegular (F := F) y₀.property)
    {c : ℝ≥0∞}
    (hc : (addHaar : Measure (LinearMap.range (defect F γ))).map
      (transverseAd (F := F) y₀.property) =
      c • addHaar)
    {ρ : ℝ} (hρ : ρ ≤ r)
    (hcpush : ((coordHaar (F := F) γ).restrict (closedBall 0 ρ)).map
        (lieChart (F := F) γ (y₀ : R)) =
      ((coordHaar (F := F) γ).map (lieDerivative hγ y₀.property hreg)).restrict
        (lieChart (F := F) γ (y₀ : R) '' closedBall 0 ρ)) :
    ((ν.prod (addHaar : Measure (centralizerAlg F γ))).restrict
        (lieCoord γ g₀ y₀ '' closedBall 0 ρ)).map (lieOrbitMap hcomm) =
      (cosetConst hγ hr μ μT * c * K₁) •
        μR.restrict (lieOrbitMap hcomm '' (lieCoord γ g₀ y₀ '' closedBall 0 ρ)) := by
  set B := closedBall (0 : Coord F γ) ρ
  have hsubB : B ⊆ closedBall 0 r := closedBall_subset_closedBall hρ
  have hcongr : ((coordHaar γ).restrict B).map (lieOrbitMap hcomm ∘ lieCoord γ g₀ y₀) =
      ((coordHaar γ).restrict B).map (unitConj g₀ ∘ lieChart γ (y₀ : R)) := by
    refine Measure.map_congr ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
    exact lieOrbitMap_lieCoord hγ hr hcomm g₀ y₀ (hsubB hx)
  have hcaem : AEMeasurable (lieChart (F := F) γ (y₀ : R)) ((coordHaar γ).restrict B) :=
    ((continuousOn_lieChart hγ hr (y₀ : R)).mono hsubB).aemeasurable measurableSet_closedBall
  have himage : lieOrbitMap hcomm '' (lieCoord γ g₀ y₀ '' B) =
      unitConj g₀ '' (lieChart γ (y₀ : R) '' B) := by
    rw [image_image, image_image]
    exact image_congr fun x hx => lieOrbitMap_lieCoord hγ hr hcomm g₀ y₀ (hsubB hx)
  have hconjR : (μR.restrict (lieChart γ (y₀ : R) '' B)).map (unitConj g₀) =
      μR.restrict (unitConj g₀ '' (lieChart γ (y₀ : R) '' B)) :=
    (restrict_image_eq_map_restrict (unitConj g₀).toMeasurableEquiv μR (hconj g₀) _).symm
  rw [restrict_image_lieCoord hγ hr hbij hpush μ μT ν hν g₀ y₀ hρ,
    Measure.map_smul _ (continuous_lieOrbitMap hcomm).measurable.aemeasurable,
    Measure.map_map (continuous_lieOrbitMap hcomm).measurable
      (measurable_lieCoord γ g₀ y₀), hcongr,
    ← AEMeasurable.map_map_of_aemeasurable (unitConj g₀).continuous.measurable.aemeasurable
      hcaem, hcpush, map_lieDerivative hγ y₀.property hreg hc, hring, smul_smul,
    Measure.restrict_smul, Measure.map_smul _ (unitConj g₀).continuous.measurable.aemeasurable,
    hconjR, himage, smul_smul, mul_assoc]

end Pushforward

section Existence

/-- Every additive Haar measure is a positive finite multiple of a given one. -/
theorem exists_eq_smul_addHaar {E : Type*} [AddGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [LocallyCompactSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] (μ' μ : Measure E) [μ'.IsAddHaarMeasure]
    [μ.IsAddHaarMeasure] : ∃ K : ℝ≥0∞, K ≠ 0 ∧ K ≠ ⊤ ∧ μ' = K • μ := by
  refine ⟨(addHaarScalarFactor μ' μ : ℝ≥0∞),
    ENNReal.coe_ne_zero.2 (addHaarScalarFactor_pos_of_isAddHaarMeasure μ' μ).ne',
    ENNReal.coe_ne_top, ?_⟩
  rw [← ENNReal.smul_def]
  exact isAddLeftInvariant_eq_smul μ' μ

variable {γ : Rˣ} (hγ : IsRegularPosition F γ) (hcomm : ∀ a b : centralizerAlg F γ, a * b = b * a)
  [MeasurableSpace (LeftQuotient (torusGroup γ))] [BorelSpace (LeftQuotient (torusGroup γ))]

include hγ in
/-- Local pushforward of the Lie orbit map with a global constant: there is one positive finite
constant `K` such that around every point `(T g₀, y₀)` with `y₀` transversally regular, inside any
neighbourhood, there is an open patch on which the Lie orbit map is an open embedding and pushes the
product of a compatible quotient measure and an additive Haar measure on the centralizer to
`K * c` times a conjugation-invariant additive Haar measure on the image, where `c` is the Haar
scaling factor of the transverse commutator `v ↦ v y₀ - y₀ v`. -/
theorem exists_lieOrbitMap_localPushforward (μ : Measure Rˣ) [μ.IsHaarMeasure]
    [μ.IsMulRightInvariant] (μT : Measure (torusGroup γ)) [μT.IsHaarMeasure]
    [μT.IsMulRightInvariant] (ν : Measure (LeftQuotient (torusGroup γ)))
    (hν : IsCompatible (torusGroup γ) μ μT ν) (μC : Measure (centralizerAlg F γ))
    [μC.IsAddHaarMeasure] (μR : Measure R) [μR.IsAddHaarMeasure]
    (hconj : ∀ g : Rˣ, μR.map (unitConj g) = μR) :
    ∃ K : ℝ≥0∞, K ≠ 0 ∧ K ≠ ⊤ ∧
      ∀ (g₀ : Rˣ) (y₀ : centralizerAlg F γ), IsTransverselyRegular (F := F) y₀.property →
      ∀ c : ℝ≥0∞, (addHaar : Measure (LinearMap.range (defect F γ))).map
          (transverseAd (F := F) y₀.property) = c • addHaar →
      ∀ N ∈ 𝓝 (leftQuotientMap (torusGroup γ) g₀, y₀),
      ∃ W : Set (LeftQuotient (torusGroup γ) × centralizerAlg F γ), W ⊆ N ∧ IsOpen W ∧
        (leftQuotientMap (torusGroup γ) g₀, y₀) ∈ W ∧
        IsOpenEmbedding (fun z : W => lieOrbitMap hcomm z.val) ∧
        ((ν.prod μC).restrict W).map (lieOrbitMap hcomm) =
          (K * c) • μR.restrict (lieOrbitMap hcomm '' W) := by
  have : ProperSpace R := FiniteDimensional.proper F R
  have : LocallyCompactSpace Rˣ := Units.isOpenEmbedding_val.locallyCompactSpace
  have : SecondCountableTopology Rˣ :=
    Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology
  have : LocallyCompactSpace (torusGroup γ) := (isClosed_torusGroup γ).locallyCompactSpace
  have : SecondCountableTopology (torusGroup γ) := IsInducing.subtypeVal.secondCountableTopology
  have : LocallyCompactSpace (LeftQuotient (torusGroup γ)) :=
    leftQuotient_locallyCompactSpace (torusGroup γ)
  have : SecondCountableTopology (LeftQuotient (torusGroup γ)) :=
    _root_.Topology.IsOpenQuotientMap.secondCountableTopology
      (leftQuotient_isOpenQuotientMap (torusGroup γ))
  have := hν.regular
  have : SigmaFinite ν := inferInstance
  obtain ⟨r', hr'⟩ := exists_isSmallRadius hγ
  obtain ⟨r₁, hr₁, hpush₁⟩ := exists_productMap_pushforward hγ
  set r := min r' r₁
  have hr0 : 0 < r := lt_min hr'.pos hr₁
  have hr : IsSmallRadius hγ r := isSmallRadius_of_le hγ hr' hr0 (min_le_left _ _)
  obtain ⟨hbij, hpush⟩ := hpush₁ r ⟨hr0, min_le_right _ _⟩
  obtain ⟨K₂, hK₂0, hK₂top, hC⟩ :=
    exists_eq_smul_addHaar μC (addHaar : Measure (centralizerAlg F γ))
  obtain ⟨K₁, hK₁0, hK₁top, hring⟩ := exists_eq_smul_addHaar (ringHaar hγ) μR
  refine ⟨K₂ * cosetConst hγ hr μ μT * K₁,
    mul_ne_zero (mul_ne_zero hK₂0 (cosetConst_ne_zero hγ hr hbij hpush μ μT)) hK₁0,
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hK₂top (cosetConst_ne_top hγ hr hbij hpush μ μT))
      hK₁top, ?_⟩
  intro g₀ y₀ hreg c hc N hN
  obtain ⟨R₀, hR₀, hloc⟩ := local_map_restrict_eq_of_hasStrictFDerivAt (coordHaar γ)
    (lieDerivative hγ y₀.property hreg) (hasStrictFDerivAt_lieChart hγ y₀.property hreg)
  have hcoord0 : ContinuousAt (lieCoord (F := F) γ g₀ y₀) 0 :=
    (continuousOn_lieCoord hγ hr g₀ y₀).continuousAt (closedBall_mem_nhds _ hr0)
  have hN' : N ∈ 𝓝 (lieCoord (F := F) γ g₀ y₀ 0) := by rwa [lieCoord_zero]
  obtain ⟨ρ₄, hρ₄, hsub₄⟩ := nhds_basis_closedBall.mem_iff.mp (hcoord0.preimage_mem_nhds hN')
  set ρ := min (min R₀ r) ρ₄
  have hρ0 : 0 < ρ := lt_min (lt_min hR₀ hr0) hρ₄
  have hρr : ρ ≤ r := (min_le_left _ _).trans (min_le_right _ _)
  obtain ⟨hcbij, hcpush⟩ := hloc ρ ⟨hρ0, (min_le_left _ _).trans (min_le_left _ _)⟩
  have hsubB : closedBall (0 : Coord F γ) ρ ⊆ closedBall 0 r := closedBall_subset_closedBall hρr
  have himage : lieOrbitMap hcomm '' (lieCoord (F := F) γ g₀ y₀ '' closedBall 0 ρ) =
      unitConj g₀ '' (lieChart (F := F) γ (y₀ : R) '' closedBall 0 ρ) := by
    rw [image_image, image_image]
    exact image_congr fun x hx => lieOrbitMap_lieCoord hγ hr hcomm g₀ y₀ (hsubB hx)
  set W := lieCoord (F := F) γ g₀ y₀ '' closedBall 0 ρ
  refine ⟨W, ?_, ?_, ⟨0, mem_closedBall_self hρ0.le, lieCoord_zero γ g₀ y₀⟩, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hsub₄ (closedBall_subset_closedBall (min_le_right _ _) hx)
  · -- the patch is a product of two open sets
    show IsOpen (lieCoord (F := F) γ g₀ y₀ '' closedBall 0 ρ)
    rw [image_lieCoord_closedBall]
    exact ((rightTranslate (torusGroup γ) g₀).isOpenMap _ (isOpen_image_cosetChart hγ hr hbij
      (IsUltrametricDist.isOpen_closedBall _ hρ0.ne')
      (closedBall_subset_closedBall hρr))).prod
      (isOpenMap_add_left y₀ _ (IsUltrametricDist.isOpen_closedBall _ hρ0.ne'))
  · -- the Lie orbit map on the compact patch is a closed embedding with open range
    have hWc : IsCompact W := (isCompact_closedBall _ _).image_of_continuousOn
      ((continuousOn_lieCoord hγ hr g₀ y₀).mono hsubB)
    have : CompactSpace W := isCompact_iff_compactSpace.mp hWc
    have hcont : Continuous (fun z : W => lieOrbitMap hcomm z.val) :=
      (continuous_lieOrbitMap hcomm).comp continuous_subtype_val
    have hinj : Function.Injective (fun z : W => lieOrbitMap hcomm z.val) := by
      rintro ⟨_, x₁, hx₁, rfl⟩ ⟨_, x₂, hx₂, rfl⟩ h
      simp only at h
      rw [lieOrbitMap_lieCoord hγ hr hcomm g₀ y₀ (hsubB hx₁),
        lieOrbitMap_lieCoord hγ hr hcomm g₀ y₀ (hsubB hx₂)] at h
      have hx := hcbij.injOn hx₁ hx₂ ((unitConj g₀).injective h)
      subst hx
      rfl
    refine ⟨(hcont.isClosedEmbedding hinj).isEmbedding, ?_⟩
    rw [← image_eq_range, himage, hcbij.image_eq]
    exact (unitConj g₀).isOpenMap _ ((lieDerivative hγ y₀.property hreg).toHomeomorph.isOpenMap _
      (IsUltrametricDist.isOpen_closedBall _ hρ0.ne'))
  · rw [hC, Measure.prod_smul_right, Measure.restrict_smul,
      Measure.map_smul _ (continuous_lieOrbitMap hcomm).measurable.aemeasurable,
      map_restrict_image_lieCoord hγ hcomm hr hbij hpush μ μT ν hν μR hring hconj g₀ y₀ hreg hc
        hρr hcpush, smul_smul]
    congr 1
    ring

end Existence

end Langlands.Analysis.WeylChart
