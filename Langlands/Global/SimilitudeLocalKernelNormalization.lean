import Langlands.Global.SimilitudeLocalKernelHaar

/-! # Normalizing Haar on a finite-place similitude kernel -/

noncomputable section

open Function MeasureTheory MeasureTheory.Measure Metric Set TopologicalSpace Topology

set_option autoImplicit false

namespace Langlands.Shimura.AlgebraInvolution

attribute [local instance] LieRing.ofAssociativeRing

variable {F A T : Type*} [NontriviallyNormedField F] [NormedRing A] [NormedAlgebra F A]
  [IsUltrametricDist A] [Group T] (σ : AlgebraInvolution F A) (f : σ.similitudes →* T)
  {P : Submodule F A} [ProperSpace P] {r : ℝ} (hr : 0 < r) (hr₁ : r < 1)

local notation "D" => closedBall (0 : σ.similitudeLieAlgebra) r
local notation "C" => σ.normSimilitudeCongruence hr.le hr₁
local notation "J" => normSimilitudeKernelCongruence σ f hr hr₁

private local instance : MeasurableSpace P := borel P
private local instance : BorelSpace P := ⟨rfl⟩
private local instance : MeasurableSpace f.ker := borel f.ker
private local instance : BorelSpace f.ker := ⟨rfl⟩
private local instance : MeasurableSpace J := borel J
private local instance : BorelSpace J := ⟨rfl⟩
private local instance : MeasurableSpace (J).toSubgroup := borel (J).toSubgroup
private local instance : BorelSpace (J).toSubgroup := ⟨rfl⟩
private local instance : IsTopologicalGroup J := inferInstanceAs (IsTopologicalGroup (J).toSubgroup)

private def normSimilitudeKernelPositiveCompacts (e : closedBall (0 : P) r ≃ₜ J) :
    PositiveCompacts f.ker where
  carrier := J
  isCompact' := by
    let : CompactSpace (closedBall (0 : P) r) :=
      isCompact_iff_compactSpace.mp (isCompact_closedBall 0 r)
    let : CompactSpace J := e.compactSpace
    simpa only [image_univ, Subtype.range_coe] using
      isCompact_univ.image (continuous_subtype_val (p := (· ∈ (J : Set f.ker))))
  interior_nonempty' := by
    rw [(J).isOpen.interior_eq]
    exact ⟨1, (J).one_mem⟩

/-- Haar on the full kernel scaled to give the norm congruence subgroup the
mass of its Lie chart ball. -/
def normSimilitudeKernelHaar (e : closedBall (0 : P) r ≃ₜ J) (μ : Measure P) : Measure f.ker :=
  μ (closedBall 0 r) • haarMeasure (normSimilitudeKernelPositiveCompacts σ f hr hr₁ e)

theorem normSimilitudeKernelHaar_apply (e : closedBall (0 : P) r ≃ₜ J) (μ : Measure P) :
    normSimilitudeKernelHaar σ f hr hr₁ e μ J = μ (closedBall 0 r) := by
  unfold normSimilitudeKernelHaar
  rw [Measure.smul_apply, smul_eq_mul]
  change μ (closedBall 0 r) *
    haarMeasure (normSimilitudeKernelPositiveCompacts σ f hr hr₁ e)
      (normSimilitudeKernelPositiveCompacts σ f hr hr₁ e) = _
  rw [haarMeasure_self, mul_one]

theorem isHaarMeasure_normSimilitudeKernelHaar (e : closedBall (0 : P) r ≃ₜ J)
    (μ : Measure P) [μ.IsAddHaarMeasure] :
    (normSimilitudeKernelHaar σ f hr hr₁ e μ).IsHaarMeasure :=
  IsHaarMeasure.smul _ (measure_closedBall_pos μ 0 hr).ne'
    (isCompact_closedBall (0 : P) r).measure_ne_top

/-- A Haar measure with the chart mass restricts to the transported measure,
by uniqueness of Haar on the compact open subgroup. -/
theorem comap_eq_normSimilitudeKernelHaarInChart
    (hP : P ≤ σ.similitudeLieAlgebra.toSubmodule) (e : D ≃ₜ C)
    (hker : ∀ x : D, f (e x).val = 1 ↔ (x.val : A) ∈ P)
    (hDist : ∀ x y, dist (σ.underlyingUnit (e x).val : A) (σ.underlyingUnit (e y).val : A) =
      dist x y) (μ : Measure P) [μ.IsAddHaarMeasure] (ν : Measure f.ker) [ν.IsHaarMeasure]
    (hν : ν J = μ (closedBall 0 r)) :
    ν.comap (J).toSubgroup.subtype =
      σ.normSimilitudeKernelHaarInChart f hr hr₁ hP e hker μ := by
  let j := (J).toSubgroup.subtype
  have hj : IsOpenEmbedding j := (J).isOpen.isOpenEmbedding_subtypeVal
  let eK := σ.normSimilitudeKernelChart f hr hr₁ hP e hker
  let : CompactSpace (closedBall (0 : P) r) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall 0 r)
  let : CompactSpace J := eK.compactSpace
  let : SecondCountableTopology (J).toSubgroup := eK.symm.isEmbedding.secondCountableTopology
  let K : PositiveCompacts J := ⟨⟨univ, isCompact_univ⟩, by simp⟩
  let νJ := ν.comap j
  let μJ := σ.normSimilitudeKernelHaarInChart f hr hr₁ hP e hker μ
  let : νJ.IsHaarMeasure := IsHaarMeasure.comap (mH := inferInstance) ν hj
  let : μJ.IsHaarMeasure := σ.isHaarMeasure_normSimilitudeKernelHaarInChart f hr hr₁ hP e hker hDist μ
  let : IsFiniteMeasure νJ := ⟨K.isCompact.measure_lt_top⟩
  let : IsFiniteMeasure μJ := ⟨K.isCompact.measure_lt_top⟩
  have hνJ : νJ K = μ (closedBall 0 r) := by
    change (ν.comap j) univ = _
    rw [hj.measurableEmbedding.comap_apply, image_univ]
    change ν (range (Subtype.val : J → f.ker)) = _
    rwa [Subtype.range_coe]
  have hμJ : μJ K = μ (closedBall 0 r) := by
    change ((μ.comap (Subtype.val : closedBall (0 : P) r → P)).map eK) univ = _
    rw [map_apply eK.continuous.measurable MeasurableSet.univ, preimage_univ,
      (MeasurableEmbedding.subtype_coe isClosed_closedBall.measurableSet).comap_apply,
      image_univ, Subtype.range_coe]
  exact (haarMeasure_unique νJ K).trans
    ((congrArg (· • haarMeasure K) (hνJ.trans hμJ.symm)).trans (haarMeasure_unique μJ K).symm)

/-- A smaller congruence subgroup has the mass of its Lie ball in an isometric
chart that sends zero to the identity. -/
theorem measure_normSimilitudeKernelCongruence_le
    (hP : P ≤ σ.similitudeLieAlgebra.toSubmodule) (e : D ≃ₜ C)
    (hker : ∀ x : D, f (e x).val = 1 ↔ (x.val : A) ∈ P)
    (hDist : ∀ x y, dist (σ.underlyingUnit (e x).val : A) (σ.underlyingUnit (e y).val : A) =
      dist x y) (μ : Measure P) [μ.IsAddHaarMeasure] (ν : Measure f.ker) [ν.IsHaarMeasure]
    (hν : ν J = μ (closedBall 0 r))
    (he0 : (σ.underlyingUnit (e ⟨0, mem_closedBall_self hr.le⟩).val : A) = 1)
    {s : ℝ} (hs : 0 < s) (hsr : s ≤ r) :
    ν (normSimilitudeKernelCongruence σ f hs (hsr.trans_lt hr₁)) = μ (closedBall 0 s) := by
  let J' := normSimilitudeKernelCongruence σ f hs (hsr.trans_lt hr₁)
  let eK := σ.normSimilitudeKernelChart f hr hr₁ hP e hker
  let j := (J).toSubgroup.subtype
  let V : Set J := j ⁻¹' (J' : Set f.ker)
  have hj : IsOpenEmbedding j := (J).isOpen.isOpenEmbedding_subtypeVal
  have hV : MeasurableSet V := (J').isOpen.measurableSet.preimage hj.continuous.measurable
  have hJV : j '' V = (J' : Set f.ker) := by
    apply image_preimage_eq_of_subset
    intro g hg
    exact ⟨⟨g, (show ‖(σ.underlyingUnit g.val : A) - 1‖ ≤ s from hg).trans hsr⟩, rfl⟩
  have hpre : eK ⁻¹' V = Subtype.val ⁻¹' closedBall (0 : P) s := by
    ext x
    let xD : D := ⟨Submodule.inclusion hP x.val, x.property⟩
    have hnorm : ‖(σ.underlyingUnit (e xD).val : A) - 1‖ = ‖(x.val : P)‖ := by
      rw [← he0, ← dist_eq_norm, hDist]
      exact dist_zero_right (xD.val : σ.similitudeLieAlgebra)
    change ‖(σ.underlyingUnit (e xD).val : A) - 1‖ ≤ s ↔ dist x.val 0 ≤ s
    rw [hnorm, dist_zero_right]
  rw [← hJV, ← hj.measurableEmbedding.comap_apply,
    σ.comap_eq_normSimilitudeKernelHaarInChart f hr hr₁ hP e hker hDist μ ν hν]
  change ((μ.comap (Subtype.val : closedBall (0 : P) r → P)).map eK) V = _
  rw [map_apply eK.continuous.measurable hV, hpre,
    (MeasurableEmbedding.subtype_coe isClosed_closedBall.measurableSet).comap_apply,
    Set.image_preimage_eq_of_subset]
  simpa only [Subtype.range_coe] using closedBall_subset_closedBall hsr

end Langlands.Shimura.AlgebraInvolution
