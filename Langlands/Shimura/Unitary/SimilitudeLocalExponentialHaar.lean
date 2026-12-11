import Langlands.Shimura.Unitary.SimilitudeLocalExponential
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # Haar measure in the local similitude exponential chart -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura.AlgebraInvolution

open Function MeasureTheory MeasureTheory.Measure Metric Set TopologicalSpace _root_.Topology
open scoped NNReal ENNReal

private theorem map_comap_closedBall_of_isometryEquiv
    {X : Type*} [NormedAddCommGroup X] [IsUltrametricDist X] [ProperSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [μ.IsAddHaarMeasure] {r : ℝ} (hr : 0 ≤ r)
    (T : closedBall (0 : X) r ≃ᵢ closedBall (0 : X) r) :
    (μ.comap (Subtype.val : closedBall (0 : X) r → X)).map T =
      μ.comap (Subtype.val : closedBall (0 : X) r → X) := by
  let D := closedBall (0 : X) r
  let j : D → X := Subtype.val
  let ν := μ.comap j
  let : IsUltrametricDist D := IsUltrametricDist.subtype (· ∈ D)
  have hj : MeasurableEmbedding j := MeasurableEmbedding.subtype_coe isClosed_closedBall.measurableSet
  let x₀ : D := ⟨0, mem_closedBall_self hr⟩
  let S : Set (Set D) := {s | ∃ x : D, ∃ t : ℝ, 0 < t ∧ s = closedBall x t}
  have hBasis : IsTopologicalBasis S := by
    apply isTopologicalBasis_of_isOpen_of_nhds
    · rintro s ⟨x, t, ht, rfl⟩
      exact IsUltrametricDist.isOpen_closedBall x ht.ne'
    · intro x U hx hU
      obtain ⟨t, ht, hsub⟩ := Metric.isOpen_iff.mp hU x hx
      exact ⟨closedBall x (t / 2), ⟨x, t / 2, half_pos ht, rfl⟩,
        mem_closedBall_self (half_pos ht).le, (closedBall_subset_ball (half_lt_self ht)).trans hsub⟩
  have hPi : IsPiSystem S := by
    rintro s ⟨x, t, ht, rfl⟩ u ⟨y, v, hv, rfl⟩ hst
    rcases IsUltrametricDist.closedBall_subset_trichotomy x y t v with hsub | hsub | hd
    · exact ⟨x, t, ht, inter_eq_left.mpr hsub⟩
    · exact ⟨y, v, hv, inter_eq_right.mpr hsub⟩
    · exact (hd.le_bot hst.choose_spec).elim
  have hUniv : closedBall x₀ (r + 1) = univ := by
    refine eq_univ_of_forall fun x => mem_closedBall.mpr ?_
    exact (mem_closedBall.mp x.property).trans (le_add_of_nonneg_right zero_le_one)
  change ν.map T = ν
  symm
  refine Measure.ext_of_generateFrom_of_cover_subset (T := {univ})
    ((BorelSpace.measurable_eq (α := D)).trans hBasis.borel_eq_generateFrom) hPi ?_
    (countable_singleton _) (sUnion_singleton _) ?_ ?_
  · intro s hs
    rw [mem_singleton_iff.mp hs, ← hUniv]
    exact ⟨x₀, r + 1, by positivity, rfl⟩
  · intro s hs
    rw [mem_singleton_iff.mp hs, hj.comap_apply, image_univ, Subtype.range_coe]
    exact (isCompact_closedBall (0 : X) r).measure_lt_top.ne
  · rintro s ⟨x, t, _, rfl⟩
    have hImage (y : D) : j '' closedBall y t = closedBall (y : X) (min t r) := by
      have hCenter := IsUltrametricDist.closedBall_eq_of_mem y.property
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact mem_closedBall.mpr (le_min (mem_closedBall.mp hw)
          (mem_closedBall.mp (hCenter ▸ w.property)))
      · intro hz
        obtain ⟨hzt, hzr⟩ := le_min_iff.mp (mem_closedBall.mp hz)
        have hzD : z ∈ D := by
          change z ∈ closedBall (0 : X) r
          rw [hCenter]
          exact mem_closedBall.mpr hzr
        exact ⟨⟨z, hzD⟩, mem_closedBall.mpr hzt, rfl⟩
    rw [map_apply T.continuous.measurable isClosed_closedBall.measurableSet,
      T.preimage_closedBall, hj.comap_apply, hj.comap_apply, hImage, hImage,
      μ.addHaar_closedBall_center (x : X), μ.addHaar_closedBall_center (T.symm x : X)]

private theorem norm_mul_eq_of_norm_sub_one_lt_one
    {A : Type*} [NormedRing A] [IsUltrametricDist A] {u : A}
    (hu : ‖u - 1‖ < 1) (a : A) : ‖u * a‖ = ‖a‖ := by
  by_cases ha : a = 0
  · simp [ha]
  have hsmall : ‖(u - 1) * a‖ < ‖a‖ := (norm_mul_le _ _).trans_lt
    (by simpa only [one_mul] using mul_lt_mul_of_pos_right hu (norm_pos_iff.mpr ha))
  simpa only [sub_mul, one_mul, sub_add_cancel] using
    (IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hsmall.ne).trans (max_eq_right hsmall.le)

variable {F A : Type*} [NontriviallyNormedField F] [NormedRing A] [NormedAlgebra F A]
    [IsUltrametricDist A] (σ : AlgebraInvolution F A)
    [MeasurableSpace σ.similitudeLieAlgebra] [BorelSpace σ.similitudeLieAlgebra]
    [MeasurableSpace σ.similitudes] [BorelSpace σ.similitudes]

/-- Additive Haar on the Lie ball, transported to the norm congruence subgroup
by the given chart. -/
def similitudeHaarInChart {r : ℝ} {hr : 0 ≤ r} {hr₁ : r < 1}
    (e : closedBall (0 : σ.similitudeLieAlgebra) r ≃ₜ σ.normSimilitudeCongruence hr hr₁)
    (μ : Measure σ.similitudeLieAlgebra) : Measure (σ.normSimilitudeCongruence hr hr₁) :=
  (μ.comap (Subtype.val : closedBall (0 : σ.similitudeLieAlgebra) r → σ.similitudeLieAlgebra)).map e

/-- Transporting additive Haar on an ultrametric ball gives group Haar when the chart
preserves distances to the underlying units and those units have distance less than one
from the identity. -/
theorem isHaarMeasure_map_comap_closedBall_of_normCongruence
    {X H C : Type*} [NormedAddCommGroup X] [IsUltrametricDist X] [ProperSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]
    [NormedRing C] [IsUltrametricDist C] {r : ℝ} (hr : 0 < r)
    (e : closedBall (0 : X) r ≃ₜ H) (u : H →* Cˣ)
    (hu : ∀ k, ‖(u k : C) - 1‖ < 1)
    (hDist : ∀ x y, dist (u (e x) : C) (u (e y) : C) = dist x y)
    (μ : Measure X) [μ.IsAddHaarMeasure] :
    ((μ.comap (Subtype.val : closedBall (0 : X) r → X)).map e).IsHaarMeasure := by
  let D := closedBall (0 : X) r
  let m := μ.comap (Subtype.val : D → X)
  let ν := m.map e
  have he : Measurable e := e.continuous.measurable
  have hMass : ν univ = μ D := by
    change (m.map e) univ = _
    rw [map_apply he MeasurableSet.univ, preimage_univ]
    have hj := MeasurableEmbedding.subtype_coe
      (isClosed_closedBall (x := (0 : X)) (ε := r)).measurableSet
    rw [hj.comap_apply, image_univ, Subtype.range_coe]
  let : ν.IsMulLeftInvariant := ⟨fun k => by
    let g (v : H) : C := u v
    have hmul (a b : H) : g (a * b) = g a * g b :=
      congrArg Units.val (_root_.map_mul u a b)
    let T₀ : D ≃ D := (e.toEquiv.trans (Equiv.mulLeft k)).trans e.symm.toEquiv
    have hT (x : D) : e (T₀ x) = k * e x := e.apply_symm_apply _
    let T : D ≃ᵢ D := ⟨T₀, Isometry.of_dist_eq fun x y => calc
      dist (T₀ x) (T₀ y) = dist (g (e (T₀ x))) (g (e (T₀ y))) := (hDist _ _).symm
      _ = dist (g (e x)) (g (e y)) := by
        rw [hT, hT, hmul, hmul, dist_eq_norm, dist_eq_norm, ← mul_sub]
        exact norm_mul_eq_of_norm_sub_one_lt_one (hu k) _
      _ = dist x y := hDist _ _⟩
    have hfun : (k * · : H → H) ∘ e = e ∘ T := funext fun x => (hT x).symm
    change (m.map e).map (k * · : H → H) = m.map e
    rw [Measure.map_map (measurable_const_mul k) he, hfun,
      ← Measure.map_map he T.continuous.measurable,
      map_comap_closedBall_of_isometryEquiv μ hr.le T]⟩
  have hD : IsCompact D := isCompact_closedBall _ _
  have hH : IsCompact (univ : Set H) := by
    let : CompactSpace D := isCompact_iff_compactSpace.mp hD
    rw [← e.surjective.range_eq]
    exact isCompact_range e.continuous
  refine isHaarMeasure_of_isCompact_nonempty_interior ν univ hH (by simp) ?_ ?_
  · rw [hMass]
    exact (IsUltrametricDist.isOpen_closedBall (0 : X) hr.ne').measure_ne_zero μ
      ⟨0, mem_closedBall_self hr.le⟩
  · rw [hMass]
    exact hD.measure_lt_top.ne

variable [FiniteDimensional F A] [ProperSpace F]

private theorem isHaarMeasure_similitudeHaarInChart {r : ℝ} (hr : 0 < r) (hr₁ : r < 1)
    (e : closedBall (0 : σ.similitudeLieAlgebra) r ≃ₜ σ.normSimilitudeCongruence hr.le hr₁)
    (hDist : ∀ x y, dist (σ.underlyingUnit (e x).val : A) (σ.underlyingUnit (e y).val : A) =
      dist x y) (μ : Measure σ.similitudeLieAlgebra) [μ.IsAddHaarMeasure] :
    (σ.similitudeHaarInChart e μ).IsHaarMeasure := by
  let L := σ.similitudeLieAlgebra
  let : IsUltrametricDist L := IsUltrametricDist.subtype (· ∈ L)
  let : ProperSpace L := FiniteDimensional.proper F L
  exact isHaarMeasure_map_comap_closedBall_of_normCongruence hr e
    (σ.underlyingUnit.comp (σ.normSimilitudeCongruence hr.le hr₁).subtype)
    (fun k => (show ‖(σ.underlyingUnit k.val : A) - 1‖ ≤ r from k.property).trans_lt hr₁) hDist μ

variable [CharZero F] [IsUltrametricDist F] [Nontrivial A]

/-- For sufficiently small radii, the restriction of group Haar to the congruence
subgroup is a positive multiple of additive Haar transported by the exponential. -/
theorem exists_localSimilitudeExponentialHaar
    (μ : Measure σ.similitudeLieAlgebra) [μ.IsAddHaarMeasure]
    (μG : Measure σ.similitudes) [μG.IsHaarMeasure] :
    ∃ ε > (0 : ℝ), ∀ (r : ℝ) (hr : 0 < r) (hr₁ : r < 1), r ≤ ε →
      ∃ e : closedBall (0 : σ.similitudeLieAlgebra) r ≃ₜ σ.normSimilitudeCongruence hr.le hr₁,
        (∀ x, (σ.underlyingUnit (e x).val : A) = NormedSpace.exp ((x.val : σ.similitudeLieAlgebra) : A)) ∧
        ∃ c : ℝ≥0, 0 < c ∧
          μG.comap (σ.normSimilitudeCongruence hr.le hr₁).subtype =
            c • σ.similitudeHaarInChart e μ := by
  let : CompleteSpace F := inferInstance
  obtain ⟨ε, hε, h⟩ := σ.exists_localSimilitudeExponential
  refine ⟨ε, hε, fun r hr hr₁ hre => ?_⟩
  obtain ⟨e, he, hDist⟩ := h r hr hr₁ hre
  let K := σ.normSimilitudeCongruence hr.le hr₁
  let ν := σ.similitudeHaarInChart e μ
  let μK := μG.comap K.subtype
  let : ν.IsHaarMeasure := σ.isHaarMeasure_similitudeHaarInChart hr hr₁ e hDist μ
  let : μK.IsHaarMeasure :=
    IsHaarMeasure.comap (mH := inferInstance) μG
      (σ.isOpen_normSimilitudeCongruence hr hr₁).isOpenEmbedding_subtypeVal
  let L := σ.similitudeLieAlgebra
  let : IsUltrametricDist L := IsUltrametricDist.subtype (· ∈ L)
  let : ProperSpace L := FiniteDimensional.proper F L
  let : LocallyCompactSpace (closedBall (0 : L) r) :=
    (IsUltrametricDist.isOpen_closedBall (0 : L) hr.ne').locallyCompactSpace
  let : LocallyCompactSpace K := e.symm.isOpenEmbedding.locallyCompactSpace
  let : SecondCountableTopology K := e.symm.isEmbedding.secondCountableTopology
  exact ⟨e, he, haarScalarFactor μK ν, haarScalarFactor_pos_of_isHaarMeasure μK ν,
    isMulLeftInvariant_eq_smul μK ν⟩

end Langlands.Shimura.AlgebraInvolution
