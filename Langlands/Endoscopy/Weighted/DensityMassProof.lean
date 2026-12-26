import Langlands.Endoscopy.Weighted.DensityMass

/-! # Proof of the mass comparison in unipotent coordinates -/

noncomputable section
open Classical Filter Topology MeasureTheory Langlands.GroupScheme
open Langlands.Endoscopy.Weighted.LogGerm
open scoped ENNReal

namespace Langlands.Endoscopy.Weighted.Unramified

universe t m v u

attribute [local instance] radicalTop radicalMeasurable

/-- If a measure `ν` on `T` has density `d ≤ τ K` with respect to `dx`, then the set of
`(x, n)` with `x ∈ T` whose whole fibre `{x} × K × {n}` lies in a measurable set `S` has
`ν ⊗ du`-measure at most the `dx ⊗ τ ⊗ du`-measure of `S`. The set is replaced by the
measurable set where the fibre mass of `S` is at least `τ K`. -/
private lemma fibre_bound {X Z N : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    [MeasurableSpace N] (ν dx : Measure X) (τ : Measure Z) (du : Measure N)
    [SigmaFinite ν] [SigmaFinite dx] [SigmaFinite τ] [SigmaFinite du]
    {T : Set X} {K : Set Z} (hT : MeasurableSet T) {d : X → ℝ≥0∞} (hd : Measurable d)
    (bound : ∀ x ∈ T, d x ≤ τ K) (density : ν.restrict T = (dx.restrict T).withDensity d)
    {S : Set ((X × Z) × N)} (hS : MeasurableSet S) :
    ∃ Q : Set (X × N), MeasurableSet Q ∧
      (∀ x n, x ∈ T → (∀ z ∈ K, ((x, z), n) ∈ S) → (x, n) ∈ Q) ∧
      (ν.prod du) Q ≤ ((dx.prod τ).prod du) S := by
  let S' : Set ((X × N) × Z) := (fun q : (X × N) × Z => ((q.1.1, q.2), q.1.2)) ⁻¹' S
  have hS' : MeasurableSet S' := hS.preimage (by fun_prop)
  let φ : X × N → ℝ≥0∞ := fun q => τ (Prod.mk q ⁻¹' S')
  have hφ : Measurable φ := measurable_measure_prodMk_left hS'
  let Q : Set (X × N) := {q | q.1 ∈ T ∧ τ K ≤ φ q}
  have hQ : MeasurableSet Q := (measurable_fst hT).inter (measurableSet_le measurable_const hφ)
  refine ⟨Q, hQ, fun x n hx hK => ⟨hx, measure_mono fun z hz => hK z hz⟩, ?_⟩
  have hQx : ∀ x, MeasurableSet (Prod.mk x ⁻¹' Q) := fun x => measurable_prodMk_left hQ
  have hsupp : (fun x => du (Prod.mk x ⁻¹' Q)).support ⊆ T := by
    intro x hx
    by_contra hxT
    apply hx
    have : Prod.mk x ⁻¹' Q = ∅ := Set.eq_empty_of_forall_notMem fun n hn => hxT hn.1
    simp [this]
  have hpt : ∀ x, d x * du (Prod.mk x ⁻¹' Q) ≤ ∫⁻ n, φ (x, n) ∂du := by
    intro x
    rw [← lintegral_indicator_const (hQx x)]
    refine lintegral_mono fun n => ?_
    by_cases hn : n ∈ Prod.mk x ⁻¹' Q
    · rw [Set.indicator_of_mem hn]
      exact (bound x hn.1).trans hn.2
    · rw [Set.indicator_of_notMem hn]
      exact zero_le
  calc (ν.prod du) Q = ∫⁻ x, du (Prod.mk x ⁻¹' Q) ∂ν := Measure.prod_apply hQ
    _ = ∫⁻ x in T, du (Prod.mk x ⁻¹' Q) ∂ν := (setLIntegral_eq_of_support_subset hsupp).symm
    _ = ∫⁻ x, d x * du (Prod.mk x ⁻¹' Q) ∂(dx.restrict T) := by
      rw [density, lintegral_withDensity_eq_lintegral_mul _ hd (measurable_measure_prodMk_left hQ)]
      rfl
    _ ≤ ∫⁻ x, ∫⁻ n, φ (x, n) ∂du ∂dx := lintegral_mono' Measure.restrict_le_self hpt
    _ = ((dx.prod τ).prod du) S := by
      rw [Measure.prod_apply hS, lintegral_prod _ (measurable_measure_prodMk_left hS).aemeasurable]
      refine lintegral_congr fun x => ?_
      have hSx : MeasurableSet ((fun r : Z × N => ((x, r.1), r.2)) ⁻¹' S) :=
        hS.preimage (by fun_prop)
      exact (Measure.prod_apply_symm hSx).symm.trans (Measure.prod_apply hSx)

/-- The Borel structure on the local field, as in the module `DensityChart`. -/
private local instance {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] : MeasurableSpace F := borel F

/-- The distribution of a function on the reference region is bounded by the mass of the
compact parameter space times the distribution of its matching function on `W`. -/
theorem densityComparison : DensityComparisonStatement.{t,m,v} := by
  intro I _ F _ _ _ _ S R A Z _ ρ J g h hg _ hm E hE
  have hm' : ∀ᵐ p ∂A.dy.prod (A.ν.prod A.du), J.f p ∈ J.L →
      ∀ z ∈ A.K, g (J.f p) = h (A.e ((p.2.1, z), p.2.2)) := hm
  let G := toMeasurable A.dz {w | w ∈ A.W ∧ h w ∈ E}
  have hG : MeasurableSet G := measurableSet_toMeasurable _ _
  obtain ⟨Q, hQ, hmem, hle⟩ := fibre_bound A.ν A.dx A.τ A.du A.mT A.md A.bound A.density
    (A.e.measurable hG)
  have hP : MeasurableSet {x | x ∈ J.L ∧ g x ∈ E} := J.measurable.inter (hg hE)
  calc ρ {x | x ∈ J.L ∧ g x ∈ E}
      = (A.dy.prod (A.ν.prod A.du)) (J.f ⁻¹' {x | x ∈ J.L ∧ g x ∈ E}) :=
        (J.measure.measure_preimage hP.nullMeasurableSet).symm
    _ ≤ (A.dy.prod (A.ν.prod A.du)) (Set.univ ×ˢ Q) := by
      apply measure_mono_ae
      filter_upwards [J.inside, hm'] with p hin hma hp
      obtain ⟨hT, hW⟩ := hin hp.1
      refine ⟨trivial, hmem p.2.1 p.2.2 hT fun z hz => ?_⟩
      apply subset_toMeasurable
      refine ⟨hW z hz, ?_⟩
      rw [← hma hp.1 z hz]
      exact hp.2
    _ = A.dy Set.univ * (A.ν.prod A.du) Q := Measure.prod_prod _ _
    _ ≤ A.dy Set.univ * A.dz {x | x ∈ A.W ∧ h x ∈ E} := by
      gcongr
      calc (A.ν.prod A.du) Q ≤ ((A.dx.prod A.τ).prod A.du) (A.e ⁻¹' G) := hle
        _ = A.dz G := A.volume.measure_preimage_equiv G
        _ = A.dz {x | x ∈ A.W ∧ h x ∈ E} := measure_toMeasurable _

/-- Positive mass along a filter is transferred by the distribution bound, after dividing
the lower bound by `1 + dy(Y)`. -/
theorem densityPositive (hc : DensityComparisonStatement.{t,m,v}) :
    DensityPositiveStatement.{t,m,v,u} := by
  intro I _ F _ _ _ _ S R A Z _ ρ J B l g h hg hh hm hpos
  obtain ⟨δ, c, M, hδ, hc0, hcM, hev⟩ := hpos
  refine ⟨δ / (1 + A.dy Set.univ), c, M, ENNReal.div_pos hδ.ne' ?_, hc0, hcM, ?_⟩
  · exact ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, measure_ne_top _ _⟩
  · filter_upwards [hev, hm] with b hb hmb
    have hcmp := hc J (g b) (h b) (hg b) (hh b) hmb (Set.Icc c M) measurableSet_Icc
    apply ENNReal.div_le_of_le_mul
    calc δ ≤ ρ {x | x ∈ J.L ∧ c ≤ g b x ∧ g b x ≤ M} := hb
      _ ≤ A.dy Set.univ * A.dz {x | x ∈ A.W ∧ h b x ∈ Set.Icc c M} := hcmp
      _ ≤ (1 + A.dy Set.univ) * A.dz {x | x ∈ A.W ∧ h b x ∈ Set.Icc c M} := by
        gcongr
        exact le_add_self
      _ = A.dz {x | x ∈ A.W ∧ c ≤ h b x ∧ h b x ≤ M} * (1 + A.dy Set.univ) := mul_comm _ _

/-- Both parts of `DensityMassStatement`. -/
theorem densityMass : DensityMassStatement.{t,m,v,u} :=
  ⟨densityComparison, densityPositive densityComparison⟩

end Langlands.Endoscopy.Weighted.Unramified
