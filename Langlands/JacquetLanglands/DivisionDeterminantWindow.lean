import Langlands.Analysis.Local.QuotientTopology
import Langlands.BaseChange.CentralQuotientWindowMeasure
import Langlands.JacquetLanglands.DivisionCentralCharacterTwist
import Langlands.JacquetLanglands.DivisionUnitCompactQuotient
import Mathlib.Algebra.GroupWithZero.Action.Center

/-! # Haar measure on the central quotient from a division determinant window -/

noncomputable section

namespace Langlands.JacquetLanglands

open Langlands.BaseChange Langlands.Plancherel Langlands.QuotientIntegration
open MeasureTheory Measure Set _root_.Topology
open scoped ENNReal

universe u

variable (F D : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [DivisionRing D] [Algebra F D]
  [FiniteDimensional F D] [TopologicalSpace D] [IsModuleTopology F D]

/-- The interval of left-multiplication determinant orders between zero and the scalar period. -/
def divisionDeterminantWindow : Set Dˣ :=
  degreeWindow (divisionNormOrder F D) (Module.finrank F D) 0

private theorem continuous_divisionNormOrder_toAdd :
    Continuous (fun g : Dˣ => (divisionNormOrder F D g).toAdd) :=
  continuous_toAdd.comp (divisionNormOrder_isLocallyConstant F D).continuous

/-- The determinant window is both open and closed. -/
theorem isClopen_divisionDeterminantWindow : IsClopen (divisionDeterminantWindow F D) := by
  refine ⟨?_, ?_⟩
  · exact (isClosed_discrete (Ico (0 : ℤ) (0 + Module.finrank F D))).preimage
      (continuous_divisionNormOrder_toAdd F D)
  · exact (isOpen_discrete (Ico (0 : ℤ) (0 + Module.finrank F D))).preimage
      (continuous_divisionNormOrder_toAdd F D)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [FiniteDimensional F D] [TopologicalSpace D] [IsModuleTopology F D] in
private theorem divisionScalar_mem_center (a : Fˣ) :
    Units.map (algebraMap F D).toMonoidHom a ∈ Subgroup.center Dˣ := by
  rw [Subgroup.mem_center_iff]
  intro x
  exact Units.ext (Algebra.commutes a.val x.val).symm

omit [TopologicalSpace D] [IsModuleTopology F D] in
private theorem divisionNormOrder_scalar_mul (a : Fˣ) (g : Dˣ) :
    (divisionNormOrder F D (Units.map (algebraMap F D).toMonoidHom a * g)).toAdd =
      (Module.finrank F D : ℤ) * (fieldOrderUnits F a).toAdd + (divisionNormOrder F D g).toAdd := by
  rw [map_mul, toAdd_mul, divisionNormOrder_scalar, toAdd_pow, nsmul_eq_mul]

omit [TopologicalSpace D] [IsModuleTopology F D] in
private theorem divisionDeterminantWindow_one_mem : (1 : Dˣ) ∈ divisionDeterminantWindow F D := by
  have hd : 0 < Module.finrank F D := Module.finrank_pos
  simp [divisionDeterminantWindow, degreeWindow, hd]

include F in
/-- The central quotient of division units is compact. -/
theorem compactSpace_divisionCentralQuotient : CompactSpace (Dˣ ⧸ Subgroup.center Dˣ) := by
  let : IsTopologicalRing D := isTopologicalRing F D
  let Z := Subgroup.center Dˣ
  let : CompactSpace (LeftQuotient Z) := compactSpace_leftQuotient_divisionUnits F D Z le_rfl
  let q : Dˣ → Dˣ ⧸ Z := QuotientGroup.mk
  let f := descend Z q fun z g => by
    change (QuotientGroup.mk ((z : Dˣ) * g) : Dˣ ⧸ Z) = QuotientGroup.mk g
    rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).mpr z.property, one_mul]
  have hf : Continuous f := (leftQuotient_isOpenQuotientMap Z).continuous_comp_iff.mp
    QuotientGroup.continuous_mk
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
    exact ⟨leftQuotientMap Z g, rfl⟩
  exact ⟨(range_eq_univ.mpr hs) ▸ isCompact_range hf⟩

variable [Algebra.IsCentral F D]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [FiniteDimensional F D] [TopologicalSpace D] [IsModuleTopology F D] in
private theorem exists_divisionScalar_of_mem_center {z : Dˣ} (hz : z ∈ Subgroup.center Dˣ) :
    ∃ a : Fˣ, Units.map (algebraMap F D).toMonoidHom a = z := by
  have hz' : z.val ∈ Subalgebra.center F D := by
    change z.val ∈ Set.center D
    exact (Subgroup.centerUnitsEquivUnitsCenter D ⟨z, hz⟩).val.property
  obtain ⟨a, ha⟩ := (Algebra.IsCentral.mem_center_iff F).mp hz'
  have ha₀ : a ≠ 0 := by
    rintro rfl
    simp at ha
  exact ⟨Units.mk0 a ha₀, Units.ext ha.symm⟩

omit [Algebra.IsCentral F D] in
private theorem exists_isCompact_scalar_of_mem_divisionWindow {K : Set Dˣ} (hK : IsCompact K) :
    ∃ B : Set Fˣ, IsCompact B ∧ ∀ (a : Fˣ) (k : Dˣ), k ∈ K →
      Units.map (algebraMap F D).toMonoidHom a * k ∈ divisionDeterminantWindow F D → a ∈ B := by
  classical
  let f : Dˣ → ℤ := fun g => |(divisionNormOrder F D g).toAdd|
  have hf : Continuous f := continuous_abs.comp (continuous_divisionNormOrder_toAdd F D)
  obtain ⟨M, hM⟩ := (hK.image hf).finite_of_discrete.bddAbove
  obtain ⟨ϖ, hϖ⟩ := fieldOrderUnits_surjective F (Multiplicative.ofAdd 1)
  let N : ℤ := M + Module.finrank F D
  refine ⟨⋃ j ∈ Finset.Icc (-N) N, (fun a => ϖ ^ j * a) '' (FML.unitGroup F : Set Fˣ), ?_, ?_⟩
  · exact (Finset.Icc (-N) N).isCompact_biUnion fun j _ =>
      (isCompact_unitGroup F).image (continuous_const.mul continuous_id)
  · intro a k hk ha
    have hkM : |(divisionNormOrder F D k).toAdd| ≤ M := hM ⟨k, hk, rfl⟩
    have hM0 : 0 ≤ M := (abs_nonneg _).trans hkM
    obtain ⟨h0, h1⟩ := ha
    rw [divisionNormOrder_scalar_mul F D] at h0 h1
    rw [abs_le] at hkM
    have hd : (1 : ℤ) ≤ Module.finrank F D := by exact_mod_cast Module.finrank_pos (R := F) (M := D)
    have hj : -N ≤ (fieldOrderUnits F a).toAdd ∧ (fieldOrderUnits F a).toAdd ≤ N := by
      dsimp [N]
      constructor
      · rcases le_or_gt 0 (fieldOrderUnits F a).toAdd with hj | hj
        · linarith
        · nlinarith
      · rcases le_or_gt (fieldOrderUnits F a).toAdd 0 with hj | hj
        · linarith
        · nlinarith
    refine Set.mem_biUnion (Finset.mem_Icc.mpr hj)
      ⟨ϖ ^ (-(fieldOrderUnits F a).toAdd) * a, ?_, ?_⟩
    · rw [SetLike.mem_coe, ← fieldOrderUnits_ker, MonoidHom.mem_ker, map_mul, map_zpow, hϖ]
      apply Multiplicative.toAdd.injective
      simp
    · group

/-- The window is compact because units admit compact representatives modulo scalars and the
    window bounds the orders of the scalar factors on a compact set of representatives. -/
theorem isCompact_divisionDeterminantWindow : IsCompact (divisionDeterminantWindow F D) := by
  let : IsTopologicalRing D := isTopologicalRing F D
  let : T2Space Dˣ := units_t2Space F D
  let : LocallyCompactSpace Dˣ := units_locallyCompactSpace F D
  let Z := Subgroup.center Dˣ
  let : CompactSpace (LeftQuotient Z) := compactSpace_leftQuotient_divisionUnits F D Z le_rfl
  have hZ : IsClosed (Z : Set Dˣ) := by
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  obtain ⟨K, hK, hKcover⟩ := leftQuotient_exists_isCompact_image Z hZ isCompact_univ
  obtain ⟨B, hB, hBK⟩ := exists_isCompact_scalar_of_mem_divisionWindow F D hK
  let i := Units.map (algebraMap F D).toMonoidHom
  have hi : Continuous i := (IsModuleTopology.continuous_of_linearMap (Algebra.linearMap F D)).units_map _
  let C := (fun p : Fˣ × Dˣ => i p.1 * p.2) '' (B ×ˢ K)
  have hC : IsCompact C := (hB.prod hK).image ((hi.comp continuous_fst).mul continuous_snd)
  refine hC.of_isClosed_subset (isClopen_divisionDeterminantWindow F D).1 ?_
  intro g hg
  have hq : leftQuotientMap Z g ∈ leftQuotientMap Z '' K := by rw [hKcover]; trivial
  obtain ⟨k, hk, hkg⟩ := hq
  have hz : g * k⁻¹ ∈ Z := QuotientGroup.rightRel_apply.mp (Quotient.exact hkg)
  obtain ⟨a, ha⟩ := exists_divisionScalar_of_mem_center F D hz
  have he : g = i a * k := by rw [show i a = g * k⁻¹ from ha, inv_mul_cancel_right]
  rw [he] at hg ⊢
  exact ⟨(a, k), ⟨hBK a k hk hg, hk⟩, rfl⟩

variable [IsTopologicalGroup Dˣ] [MeasurableSpace Dˣ] [BorelSpace Dˣ]
  [MeasurableSpace (Dˣ ⧸ Subgroup.center Dˣ)] [BorelSpace (Dˣ ⧸ Subgroup.center Dˣ)]

omit [Algebra.IsCentral F D] in
/-- Pushforward of Haar measure restricted to the determinant window along the central quotient. -/
def divisionWindowMeasure (μ : Measure Dˣ) : Measure (Dˣ ⧸ Subgroup.center Dˣ) :=
  (μ.restrict (divisionDeterminantWindow F D)).map QuotientGroup.mk

omit [Algebra.IsCentral F D] [FiniteDimensional F D] [IsModuleTopology F D] [IsTopologicalGroup Dˣ] in
theorem divisionWindowMeasure_apply (μ : Measure Dˣ) {A : Set (Dˣ ⧸ Subgroup.center Dˣ)}
    (hA : MeasurableSet A) :
    divisionWindowMeasure F D μ A = μ (QuotientGroup.mk ⁻¹' A ∩ divisionDeterminantWindow F D) := by
  rw [divisionWindowMeasure, Measure.map_apply QuotientGroup.continuous_mk.measurable hA,
    Measure.restrict_apply (QuotientGroup.continuous_mk.measurable hA)]

omit [Algebra.IsCentral F D] in
/-- The degree-window measure is left invariant on the central quotient. -/
theorem divisionWindowMeasure_isMulLeftInvariant (μ : Measure Dˣ) [μ.IsMulLeftInvariant] :
    (divisionWindowMeasure F D μ).IsMulLeftInvariant := by
  obtain ⟨ϖ, hϖ⟩ := fieldOrderUnits_surjective F (Multiplicative.ofAdd 1)
  let w := divisionNormOrder F D
  let s := Units.map (algebraMap F D).toMonoidHom ϖ
  have hs : (w s).toAdd = Module.finrank F D := by
    dsimp only [w, s]
    rw [divisionNormOrder_scalar, hϖ, toAdd_pow, nsmul_eq_mul]
    exact mul_one _
  have hsZ : s ∈ Subgroup.center Dˣ := divisionScalar_mem_center F D ϖ
  have hd : 0 < Module.finrank F D := Module.finrank_pos
  have hwm : Measurable fun g : Dˣ => (w g).toAdd := (continuous_divisionNormOrder_toAdd F D).measurable
  refine (forall_measure_preimage_mul_iff _).mp fun q A hA => ?_
  induction q using QuotientGroup.induction_on with
  | H g =>
    have hA' : MeasurableSet ((fun h => (QuotientGroup.mk g : Dˣ ⧸ Subgroup.center Dˣ) * h) ⁻¹' A) :=
      measurable_const_mul _ hA
    rw [divisionWindowMeasure_apply F D μ hA', divisionWindowMeasure_apply F D μ hA]
    have hP : MeasurableSet (QuotientGroup.mk ⁻¹' A : Set Dˣ) :=
      QuotientGroup.continuous_mk.measurable hA
    have hW : divisionDeterminantWindow F D =
        (fun h => g * h) ⁻¹' degreeWindow w (Module.finrank F D) (w g).toAdd := by
      rw [degreeWindow_mul_left, sub_self]
      rfl
    change μ ((fun h => g * h) ⁻¹' (QuotientGroup.mk ⁻¹' A) ∩ divisionDeterminantWindow F D) = _
    conv_lhs => rw [hW, ← Set.preimage_inter, measure_preimage_mul]
    refine measure_inter_degreeWindow_eq w hwm hd hs μ hP ?_ _ _
    intro k h
    simp only [Set.mem_preimage, QuotientGroup.mk_mul,
      (QuotientGroup.eq_one_iff _).mpr ((Subgroup.center Dˣ).zpow_mem hsZ k), one_mul]

/-- Haar measure on division units gives Haar measure on the central quotient by the window. -/
theorem divisionWindowMeasure_isHaarMeasure (μ : Measure Dˣ) [μ.IsHaarMeasure] :
    (divisionWindowMeasure F D μ).IsHaarMeasure := by
  let : CompactSpace (Dˣ ⧸ Subgroup.center Dˣ) := compactSpace_divisionCentralQuotient F D
  let : (divisionWindowMeasure F D μ).IsMulLeftInvariant := divisionWindowMeasure_isMulLeftInvariant F D μ
  have hm : divisionWindowMeasure F D μ univ = μ (divisionDeterminantWindow F D) := by
    rw [divisionWindowMeasure_apply F D μ MeasurableSet.univ, preimage_univ, univ_inter]
  refine isHaarMeasure_of_isCompact_nonempty_interior _ univ isCompact_univ (by simp) ?_ ?_
  · rw [hm]
    exact ((isClopen_divisionDeterminantWindow F D).2.measure_pos μ
      ⟨1, divisionDeterminantWindow_one_mem F D⟩).ne'
  · rw [hm]
    exact (isCompact_divisionDeterminantWindow F D).measure_lt_top.ne

end Langlands.JacquetLanglands
