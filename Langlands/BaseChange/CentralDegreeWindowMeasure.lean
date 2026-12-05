import Langlands.BaseChange.CentralQuotientWindowMeasure

/-! # Haar measures on `GL_n(F)` modulo its centre from general degree windows

Generalizations of the window measure of `Langlands.BaseChange.CentralQuotientWindowMeasure`:
the window may be cut out by any continuous homomorphism `w : GL_n(F) → ℤ` whose value on
some scalar matrix is the window width, and integrals of functions periodic under that scalar
over such a window are invariant under left translation. -/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory Set

universe u

section Window

variable {H : Type*} [Group H]

/-- The integral of an invariant function over a degree window is unchanged by
left translation of its argument. The powers of `s` are the periods of the
function, and the window width is the degree of `s`. -/
theorem setIntegral_degreeWindow_comp_mul_left [MeasurableSpace H] [MeasurableMul H]
    (w : H →* Multiplicative ℤ) (hw : Measurable fun h => (w h).toAdd)
    {k : ℕ} (hk : 0 < k) {s : H} (hs : (w s).toAdd = k)
    (μ : Measure H) [μ.IsMulLeftInvariant] (f : H → ℂ)
    (hf : ∀ a : Subgroup.zpowers s, ∀ g, f (a.val * g) = f g) (h : H) :
    (∫ g in degreeWindow w k 0, f (h * g) ∂μ) = ∫ g in degreeWindow w k 0, f g ∂μ := by
  have hm (d : ℤ) : MeasurableSet (degreeWindow w k d) :=
    hw (MeasurableSet.of_discrete (s := Ico d (d + k)))
  have hD : degreeWindow w k 0 = (fun g => h * g) ⁻¹' degreeWindow w k (w h).toAdd := by
    rw [degreeWindow_mul_left, sub_self]
  calc
    _ = ∫ g in degreeWindow w k (w h).toAdd, f g ∂μ := by
      rw [hD]
      exact (measurePreserving_mul_left μ h).setIntegral_preimage_emb
        (MeasurableEquiv.mulLeft h).measurableEmbedding f _
    _ = _ := (isFundamentalDomain_degreeWindow w hk hs _ μ (hm _)).setIntegral_eq
      (isFundamentalDomain_degreeWindow w hk hs 0 μ (hm 0)) hf


end Window

section GeneralLinear

open Plancherel

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (n : ℕ)


/-- If the determinant order of `a k` has bounded absolute value for `k` in a compact
set `K`, then `a` lies in a compact set of units depending only on the bound and `K`. -/
theorem exists_isCompact_scalar_of_abs_determinantOrder_le (hn : 0 < n) (L : ℕ)
    {K : Set (GeneralLinear n F)}
    (hK : IsCompact K) :
    ∃ B : Set Fˣ, IsCompact B ∧ ∀ (a : Fˣ), ∀ k ∈ K,
      |(determinantOrder F n (GeneralLinear.scalar a * k)).toAdd| ≤ (L : ℤ) → a ∈ B := by
  classical
  let f : GeneralLinear n F → ℤ := fun g => |(determinantOrder F n g).toAdd|
  have hf : Continuous f := continuous_abs.comp (continuous_determinantOrder_toAdd F n)
  have hfin : (f '' K).Finite := (hK.image hf).finite_of_discrete
  obtain ⟨M, hM⟩ := hfin.bddAbove
  obtain ⟨ϖ, hϖ⟩ := fieldOrderUnits_surjective F (Multiplicative.ofAdd 1)
  let N : ℤ := M + L
  refine ⟨⋃ j ∈ Finset.Icc (-N) N, (fun u => ϖ ^ j * u) '' (FML.unitGroup F : Set Fˣ), ?_, ?_⟩
  · exact (Finset.Icc (-N) N).isCompact_biUnion fun j _ =>
      (isCompact_unitGroup F).image (continuous_const.mul continuous_id)
  · intro a k hk ha
    have hkM : |(determinantOrder F n k).toAdd| ≤ M := hM ⟨k, hk, rfl⟩
    have hM0 : 0 ≤ M := (abs_nonneg _).trans hkM
    have hdeg := determinantOrder_scalar_mul F n a k
    obtain ⟨h0, h1⟩ := abs_le.mp ha
    rw [hdeg] at h0 h1
    rw [abs_le] at hkM
    have hn1 : (1 : ℤ) ≤ n := by exact_mod_cast hn
    have hj : -N ≤ (fieldOrderUnits F a).toAdd ∧ (fieldOrderUnits F a).toAdd ≤ N := by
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
    · simp only
      group

variable [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]
  [MeasurableSpace (GeneralLinear n F ⧸ Subgroup.center (GeneralLinear n F))]
  [BorelSpace (GeneralLinear n F ⧸ Subgroup.center (GeneralLinear n F))]

/-- The image in `G / Z` of the Haar measure restricted to an integer degree window. -/
def centralDegreeWindowMeasure (w : GeneralLinear n F →* Multiplicative ℤ) (k : ℕ)
    (μ : Measure (GeneralLinear n F)) :
    Measure (GeneralLinear n F ⧸ Subgroup.center (GeneralLinear n F)) :=
  (μ.restrict (degreeWindow w k 0)).map QuotientGroup.mk

theorem centralDegreeWindowMeasure_apply (w : GeneralLinear n F →* Multiplicative ℤ)
    (k : ℕ) (μ : Measure (GeneralLinear n F))
    {A : Set (GeneralLinear n F ⧸ Subgroup.center (GeneralLinear n F))} (hA : MeasurableSet A) :
    centralDegreeWindowMeasure F n w k μ A = μ (QuotientGroup.mk ⁻¹' A ∩ degreeWindow w k 0) := by
  rw [centralDegreeWindowMeasure, Measure.map_apply QuotientGroup.continuous_mk.measurable hA,
    Measure.restrict_apply (QuotientGroup.continuous_mk.measurable hA)]

/-- The window measure is left invariant when the width is the degree of a scalar matrix. -/
theorem centralDegreeWindowMeasure_isMulLeftInvariant
    (w : GeneralLinear n F →* Multiplicative ℤ)
    (hw : Continuous fun g => (w g).toAdd) {k : ℕ} (hk : 0 < k) {s : Fˣ}
    (hs : (w (GeneralLinear.scalar s)).toAdd = k) (μ : Measure (GeneralLinear n F))
    [μ.IsMulLeftInvariant] : (centralDegreeWindowMeasure F n w k μ).IsMulLeftInvariant := by
  refine (forall_measure_preimage_mul_iff _).mp fun q A hA => ?_
  induction q using QuotientGroup.induction_on with
  | H g =>
  have hA' : MeasurableSet
      ((fun h => (QuotientGroup.mk g : GeneralLinear n F ⧸ Subgroup.center _) * h) ⁻¹' A) :=
    measurable_const_mul _ hA
  rw [centralDegreeWindowMeasure_apply F n w k μ hA', centralDegreeWindowMeasure_apply F n w k μ hA]
  have hP : MeasurableSet (QuotientGroup.mk ⁻¹' A : Set (GeneralLinear n F)) :=
    QuotientGroup.continuous_mk.measurable hA
  have hD : degreeWindow w k 0 = (fun h => g * h) ⁻¹' degreeWindow w k (w g).toAdd := by
    rw [degreeWindow_mul_left, sub_self]
  change μ ((fun h => g * h) ⁻¹' (QuotientGroup.mk ⁻¹' A) ∩ degreeWindow w k 0) = _
  conv_lhs => rw [hD, ← Set.preimage_inter, measure_preimage_mul]
  refine measure_inter_degreeWindow_eq w hw.measurable hk hs μ hP ?_ _ _
  intro j h
  simp only [Set.mem_preimage]
  rw [← map_zpow, mk_scalar_mul]

/-- The window measure is Haar when the window has scalar period `k` and bounds the
ordinary determinant order in absolute value. -/
theorem centralDegreeWindowMeasure_isHaarMeasure (hn : 0 < n)
    (w : GeneralLinear n F →* Multiplicative ℤ)
    (hw : Continuous fun g => (w g).toAdd) {k : ℕ} (hk : 0 < k) {s : Fˣ}
    (hs : (w (GeneralLinear.scalar s)).toAdd = k) (μ : Measure (GeneralLinear n F))
    [μ.IsHaarMeasure] (L : ℕ)
    (hord : ∀ g ∈ degreeWindow w k 0, |(determinantOrder F n g).toAdd| ≤ (L : ℤ)) :
    (centralDegreeWindowMeasure F n w k μ).IsHaarMeasure := by
  have := LocalFieldTopology.generalLinear_t2Space F n
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F n
  have := centralDegreeWindowMeasure_isMulLeftInvariant F n w hw hk hs μ
  obtain ⟨K₀, hK₀c, -⟩ := LocalFieldTopology.generalLinear_compactOpen F n univ Filter.univ_mem
  let D := degreeWindow w k 0
  have hDo : IsOpen D := (isOpen_discrete (Ico (0 : ℤ) (0 + (k : ℤ)))).preimage hw
  obtain ⟨B, hB, hBK⟩ := exists_isCompact_scalar_of_abs_determinantOrder_le F n hn L hK₀c
  let C := (fun p : Fˣ × GeneralLinear n F => GeneralLinear.scalar p.1 * p.2) ''
    (B ×ˢ (K₀ : Set (GeneralLinear n F)))
  have hC : IsCompact C := (hB.prod hK₀c).image
    (((GeneralLinear.scalarContinuous (R := F) (n := n)).continuous.comp continuous_fst).mul
      continuous_snd)
  have hopen : IsOpen (QuotientGroup.mk '' (K₀ : Set (GeneralLinear n F)) :
      Set (GeneralLinear n F ⧸ Subgroup.center (GeneralLinear n F))) :=
    QuotientGroup.isOpenMap_coe _ K₀.isOpen
  refine Measure.isHaarMeasure_of_isCompact_nonempty_interior _ (QuotientGroup.mk '' (K₀ : Set _))
    (hK₀c.image QuotientGroup.continuous_mk) ?_ ?_ ?_
  · rw [hopen.interior_eq]
    exact ⟨_, 1, K₀.one_mem, rfl⟩
  · rw [centralDegreeWindowMeasure_apply F n w k μ hopen.measurableSet]
    refine (pos_iff_ne_zero.mp ?_)
    refine lt_of_lt_of_le ?_ (measure_mono (Set.inter_subset_inter_left _
      (Set.subset_preimage_image _ _)))
    refine (K₀.isOpen.inter hDo).measure_pos μ
      ⟨1, K₀.one_mem, ?_⟩
    simp [D, degreeWindow, hk]
  · rw [centralDegreeWindowMeasure_apply F n w k μ hopen.measurableSet]
    refine ne_top_of_le_ne_top hC.measure_lt_top.ne (measure_mono ?_)
    rintro g ⟨⟨x, hx, hxg⟩, hgD⟩
    obtain ⟨a, ha⟩ := exists_scalar_of_mem_center F n (QuotientGroup.eq.mp hxg)
    have hg : g = GeneralLinear.scalar a * x :=
      calc g = x * (x⁻¹ * g) := by group
        _ = x * GeneralLinear.scalar a := by rw [ha]
        _ = GeneralLinear.scalar a * x :=
          Subgroup.mem_center_iff.mp (scalar_mem_center F n a) x
    rw [hg] at hgD ⊢
    exact ⟨(a, x), ⟨hBK a x hx (hord _ hgD), hx⟩, rfl⟩

end GeneralLinear

end Langlands.BaseChange
