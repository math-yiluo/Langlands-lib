import Langlands.Global.CanonicalQuotientFiniteLevelIntertwiner
import Langlands.Analysis.Local.ScaledMeasureL2Equiv
import Langlands.Shimura.Unitary.HarrisClozelCompactTraceFormulas
import Langlands.Shimura.Unitary.HarrisUnitaryArchimedeanTopology
import Langlands.Shimura.Unitary.HarrisUnitaryQuotientMeasure

/-! # Finite-level localization in the Harris unitary model -/

noncomputable section

open MeasureTheory NumberField
open scoped CategoryTheory.MonObj Classical ENNReal Matrix.Norms.Operator

set_option autoImplicit false

namespace Langlands.Shimura.CentralSimpleUnitaryData

open Langlands.Global Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme
open Langlands.QuotientIntegration Langlands.LinearLieGroup AdelicGroupPoints

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F] [Ring A] [Algebra E A] [Algebra F A]
  [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

set_option hygiene false in
local notation "G₀" => D.rationalUnitaryGroupScheme
set_option hygiene false in
local notation "G∞" => InfiniteAdelicGroupPoints ℚ G₀
set_option hygiene false in
local notation "Gℝ" => HarrisUnitaryGroup n (E →+* ℝ) C.distinguished
set_option hygiene false in
local notation "e" => D.unitaryInfiniteChartContinuousEquiv C
set_option hygiene false in
local notation "ΔU" => Δ.map (e).toMonoidHom

private local instance : Fintype (E →+* ℝ) := Fintype.ofFinite _
private local instance : LocallyCompactSpace Gℝ :=
  (isExpLieAlgebra_of_isClosed Gℝ (isClosed_harrisUnitaryGroup n (E →+* ℝ) C.distinguished)).locallyCompactSpace
private local instance : MeasurableSpace Gℝ := borel Gℝ
private local instance : BorelSpace Gℝ := ⟨rfl⟩

/-- A nonzero bounded intertwiner into the Harris model of a compact real quotient. -/
structure HarrisUnitaryFiniteLevelIntertwiner {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℂ V] (ρ : G∞ →* (V →L[ℂ] V)) where
  subgroup : Subgroup Gℝ
  discrete : DiscreteTopology subgroup
  compact : CompactSpace (LeftQuotient subgroup)
  realization : HarrisUnitaryQuotientL2 n (E →+* ℝ) C.distinguished subgroup
  map : V →L[ℂ] Lp ℂ 2 realization.measure
  map_ne_zero : map ≠ 0
  intertwines : ∀ g v, map (ρ ((e).symm g) v) = realization.rightAction g (map v)

variable (Δ : Subgroup G∞)

private def harrisQuotientChart : LeftCosetSpace Δ ≃ₜ LeftQuotient ΔU :=
  Homeomorph.Quotient.congr (e).toHomeomorph (by
    intro x y
    rw [QuotientGroup.rightRel_apply, QuotientGroup.rightRel_apply]
    change y * x⁻¹ ∈ Δ ↔ e y * (e x)⁻¹ ∈ ΔU
    rw [← map_inv, ← map_mul]
    exact (Subgroup.mem_map_iff_mem (f := (e).toMonoidHom) (e).injective).symm)

private theorem harrisQuotientChart_rightTranslate (g : G∞) (q : LeftCosetSpace Δ) :
    harrisQuotientChart D C Δ (LeftCosetSpace.rightTranslate Δ g q) =
      rightTranslate ΔU (e g) (harrisQuotientChart D C Δ q) := by
  obtain ⟨x, rfl⟩ := LeftCosetSpace.mk_surjective Δ q
  change leftQuotientMap ΔU (e (x * g)) = leftQuotientMap ΔU (e x * e g)
  rw [map_mul]

private local instance : MeasurableSpace (LeftCosetSpace Δ) := borel _
private local instance : BorelSpace (LeftCosetSpace Δ) := ⟨rfl⟩
private local instance (Γ : Subgroup Gℝ) : MeasurableSpace (LeftQuotient Γ) := borel _
private local instance (Γ : Subgroup Gℝ) : BorelSpace (LeftQuotient Γ) := ⟨rfl⟩
private local instance (Γ : Subgroup Gℝ) : MeasurableSpace Γ := borel _
private local instance (Γ : Subgroup Gℝ) : BorelSpace Γ := ⟨rfl⟩

private theorem harrisQuotientChart_map_rightInvariant
    (ν : Measure (LeftCosetSpace Δ))
    (hν : ∀ g, MeasurePreserving (LeftCosetSpace.rightTranslate Δ g) ν ν) (g : Gℝ) :
    MeasurePreserving (rightTranslate ΔU g)
      (ν.map (harrisQuotientChart D C Δ)) (ν.map (harrisQuotientChart D C Δ)) := by
  let q := harrisQuotientChart D C Δ
  have hcomm : (rightTranslate ΔU g : LeftQuotient ΔU → LeftQuotient ΔU) ∘ q =
      q ∘ LeftCosetSpace.rightTranslate Δ ((e).symm g) := by
    funext x
    simpa only [ContinuousMulEquiv.apply_symm_apply, Function.comp_apply, q] using
      (harrisQuotientChart_rightTranslate D C Δ ((e).symm g) x).symm
  have ht := (rightTranslate ΔU g).continuous.measurable
  refine ⟨ht, ?_⟩
  change Measure.map (rightTranslate ΔU g) (ν.map q) = ν.map q
  rw [Measure.map_map ht q.continuous.measurable, hcomm,
    ← Measure.map_map q.continuous.measurable (hν ((e).symm g)).measurable,
    (hν ((e).symm g)).map_eq]

omit [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] in
private theorem exists_harrisQuotientHaarScale (Γ : Subgroup Gℝ) [DiscreteTopology Γ]
    [CompactSpace (LeftQuotient Γ)] (ν : Measure (LeftQuotient Γ)) [IsFiniteMeasure ν]
    (hne : ν ≠ 0) (hν : ∀ g, MeasurePreserving (rightTranslate Γ g) ν ν) :
    ∃ c : ℝ, 0 < c ∧ ν = ENNReal.ofReal c •
      (harrisUnitaryQuotientL2 n (E →+* ℝ) C.distinguished Γ inferInstance inferInstance).measure := by
  let hΔ : IsClosed (Γ : Set Gℝ) := Subgroup.isClosed_of_discreteTopology (U := Γ)
  let : T2Space (LeftQuotient Γ) := leftQuotient_t2Space Γ hΔ
  let : SecondCountableTopology Gℝ := secondCountableTopology_subgroup Gℝ
  let : SecondCountableTopology (LeftQuotient Γ) :=
    TopologicalSpace.Quotient.secondCountableTopology (leftQuotient_isOpenQuotientMap Γ).isOpenMap
  let : ν.Regular := inferInstance
  let : (Measure.count : Measure Γ).IsHaarMeasure :=
    { lt_top_of_isCompact := fun _ h => Measure.count_apply_lt_top.mpr h.finite_of_discrete
      open_pos := fun _ _ h => Measure.count_ne_zero h }
  let : (Measure.count : Measure Γ).Regular := inferInstance
  let L := harrisUnitaryQuotientL2 n (E →+* ℝ) C.distinguished Γ inferInstance inferInstance
  have hL := harrisUnitaryQuotientL2_isCompatible n (E →+* ℝ) C.distinguished Γ
    inferInstance inferInstance
  let : L.measure.Regular := hL.regular
  exact exists_pos_smul_eq_of_rightInvariant_quotient Γ hΔ Measure.count ν L.measure
    hne hL.nonzero hν hL.right_invariant

set_option maxHeartbeats 650000 in
/-- A nonzero archimedean intertwiner on the canonical unitary quotient localizes
into the Harris square-integrable quotient model for a discrete cocompact subgroup. -/
theorem exists_harrisUnitaryFiniteLevelIntertwiner (hdiv : D.IsDivision)
    (hG₀ : IsConnectedReductive G₀) {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (ρ : G∞ →* (V →L[ℂ] V)) (J : V →L[ℂ] Lp ℂ 2 (canonicalMeasure ℚ G₀)) (hne : J ≠ 0)
    (hJ : ∀ g v, J (ρ g v) = canonicalL2BoundedRightAction hG₀ (ofInfinite ℚ G₀ g) (J v)) :
    Nonempty (HarrisUnitaryFiniteLevelIntertwiner D C ρ) := by
  have hΓ : IsDiscrete (canonicalRationalSubgroup ℚ G₀ : Set (AdelicGroupPoints ℚ G₀)) := by
    rw [HarrisClozel.rationalUnitaryCanonicalRationalSubgroup D hdiv]
    exact isDiscrete_rationalSubgroup ℚ G₀
  obtain ⟨Δ, hΔ, hcompact, ν, hfin, hν, T, hT, hTe⟩ :=
    exists_canonicalFiniteLevelRealIntertwiner G₀ hG₀ ρ
      (D.compactSpace_rationalUnitaryCanonicalQuotient hdiv hG₀) hΓ J hne hJ
  let : DiscreteTopology Δ := hΔ
  let : CompactSpace (LeftCosetSpace Δ) := hcompact
  let q := harrisQuotientChart D C Δ
  let : CompactSpace (LeftQuotient ΔU) := q.compactSpace
  let : DiscreteTopology ΔU := SetLike.isDiscrete_iff_discreteTopology.mp
    ((SetLike.isDiscrete_iff_discreteTopology.mpr hΔ).image (e).toHomeomorph.isInducing)
  let νchart := ν.map q
  let : IsFiniteMeasure ν := hfin
  let : IsFiniteMeasure νchart := Measure.isFiniteMeasure_map ν _
  have hν0 : ν ≠ 0 := by
    intro h0
    apply hT
    apply ContinuousLinearMap.ext
    intro v
    apply Lp.ext
    have hae : ∀ᵐ _q ∂ν, False := by rw [h0, ae_zero]; exact Filter.eventually_bot
    exact hae.mono fun _ h => h.elim
  have hμ0 : νchart ≠ 0 := (Measure.map_ne_zero_iff q.continuous.measurable.aemeasurable).mpr hν0
  let L := harrisUnitaryQuotientL2 n (E →+* ℝ) C.distinguished ΔU inferInstance inferInstance
  obtain ⟨c, hc, heq⟩ := exists_harrisQuotientHaarScale D C ΔU νchart hμ0
    (harrisQuotientChart_map_rightInvariant D C Δ ν hν)
  have hmap : Measure.map q.toMeasurableEquiv ν = ENNReal.ofReal c • L.measure := heq
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  have hct : ENNReal.ofReal c ≠ ∞ := ENNReal.ofReal_ne_top
  let B := MeasureTransport.l2Equiv q.toMeasurableEquiv hmap hc0 hct
  let S := B.symm.toContinuousLinearMap.comp T
  have hS : S ≠ 0 := by
    intro h0
    apply hT
    apply ContinuousLinearMap.ext
    intro v
    apply B.symm.injective
    change S v = B.symm 0
    rw [map_zero, h0, zero_apply]
  refine ⟨⟨ΔU, inferInstance, inferInstance, L, S, hS, fun g v => ?_⟩⟩
  let a := (e).symm g
  change B.symm (T (ρ a v)) = L.rightAction g (B.symm (T v))
  rw [hTe]
  have hp : ∀ᵐ x ∂L.measure,
      (Lp.compMeasurePreserving _ (hν a) (T v) : LeftCosetSpace Δ → ℂ) (q.symm x) =
        (T v) (LeftCosetSpace.rightTranslate Δ a (q.symm x)) := by
    have h := Lp.coeFn_compMeasurePreserving (T v) (hν a)
    have he := (MeasureTransport.ae_pullback_iff q.toMeasurableEquiv hmap hc0
      (p := fun x => (Lp.compMeasurePreserving _ (hν a) (T v) : LeftCosetSpace Δ → ℂ)
          (q.symm x) = (T v) (LeftCosetSpace.rightTranslate Δ a (q.symm x)))).mp
    apply he
    have hq (x : LeftCosetSpace Δ) : q.symm (q.toMeasurableEquiv x) = x :=
      q.symm_apply_apply x
    filter_upwards [h] with x hx
    rw [hq]
    exact hx
  have hcomm (x : LeftQuotient ΔU) : LeftCosetSpace.rightTranslate Δ a (q.symm x) =
      q.symm (rightTranslate ΔU g x) := by
    apply q.injective
    rw [q.apply_symm_apply]
    exact (harrisQuotientChart_rightTranslate D C Δ a (q.symm x)).trans (by
      simp only [a, ContinuousMulEquiv.apply_symm_apply, q, Homeomorph.apply_symm_apply])
  apply Lp.ext
  have h₁ := MeasureTransport.coeFn_l2Equiv_symm q.toMeasurableEquiv hmap hc0 hct
    (Lp.compMeasurePreserving _ (hν a) (T v))
  have h₂ := MeasureTransport.coeFn_l2Equiv_symm q.toMeasurableEquiv hmap hc0 hct (T v)
  have h₃ := L.rightAction_apply g (B.symm (T v))
  have h₄ := (harrisUnitaryQuotientL2_measurePreserving ΔU L g).quasiMeasurePreserving.ae_eq_comp h₂
  filter_upwards [h₁, hp, h₃, h₄] with x hx hpx htx hrx
  exact hx.trans (hpx.trans ((congrArg (T v) (hcomm x)).trans (hrx.symm.trans htx.symm)))

end Langlands.Shimura.CentralSimpleUnitaryData
