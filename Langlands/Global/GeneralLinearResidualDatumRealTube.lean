import Langlands.Global.GeneralLinearResidualDatumSegmentAlignment

/-! # Uniform neighbourhoods of interval planes -/
noncomputable section
open Filter Metric Set
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Langlands.Global.GeneralLinearResidual.HeightIntervalChart
variable {b : ℕ} (D : HeightIntervalChart b)

/-- The tube of real width `ε` about the prescribed slot heights, allowing
arbitrary imaginary parts. -/
def realTube (x : D.Centre) (ε : ℝ) : Set (Fin b → ℂ) :=
  {s | ∀ i, |(s i).re - (D.planeParameter x 0 i).re| < ε}

theorem isOpen_realTube (x : D.Centre) (ε : ℝ) : IsOpen (D.realTube x ε) := by
  rw [realTube, ofPred_forall]
  apply isOpen_iInter_of_finite
  intro i
  exact isOpen_lt (((Complex.continuous_re.comp (continuous_apply i)).sub continuous_const).abs)
    continuous_const

theorem planeParameter_mem_realTube (x : D.Centre) {ε : ℝ} (hε : 0 < ε)
    (v : IntervalCentreEuclideanSpace D.m D.d) : D.planeParameter x v ∈ D.realTube x ε := by
  intro i
  rw [planeParameter_re_top, planeParameter_re_top, sub_self, abs_zero]
  exact hε

theorem realTube_mono (x : D.Centre) {δ ε : ℝ} (h : δ ≤ ε) : D.realTube x δ ⊆ D.realTube x ε :=
  fun _ hs i => (hs i).trans_le h

theorem perturbedLine_re (x : D.Centre) (u w : IntervalCentreEuclideanSpace D.m D.d)
    (ζ z : ℂ) (i : Fin b) :
    (D.perturbedLine x u w ζ z i).re = (D.planeParameter (D.segmentCentre x u ζ.re) 0 i).re +
      z.re * (D.slots i).1.val := by
  simp [perturbedLine, lineParameter, intervalArray, intervalCentreLine, planeParameter,
    segmentCentre, blockDirection]

/-- A common strip and transverse disc for all imaginary heights. The nonnegative
factor `N` can be the number of denominator factors used in successive divisions. -/
theorem exists_strip_realTube (x : D.Centre) (u : IntervalCentreEuclideanSpace D.m D.d)
    (a : ℝ) {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    ∃ l r R : ℝ, a ∈ Ioo l r ∧ 0 < R ∧
      ∀ (w : IntervalCentreEuclideanSpace D.m D.d) (ζ : ℂ), ζ.re ∈ Icc l r →
        ∀ z ∈ closedBall (0 : ℂ) (N * R),
          D.perturbedLine x u w ζ z ∈ D.realTube (D.segmentCentre x u a) ε := by
  let f : ℝ × ℂ → Fin b → ℂ := fun p => D.perturbedLine x u 0 p.1 p.2
  have hf : Continuous f := by
    apply continuous_pi
    intro i
    simp only [f, perturbedLine, Pi.add_apply, Pi.smul_apply, smul_eq_mul, lineParameter,
      intervalArray, intervalCentreLine]
    fun_prop
  have hm : f (a, 0) ∈ D.realTube (D.segmentCentre x u a) ε := by
    intro i
    simp [f, perturbedLine_re, hε]
  obtain ⟨δ, hδ, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((hf.continuousAt (x := (a, 0))).preimage_mem_nhds ((D.isOpen_realTube _ _).mem_nhds hm))
  let R := δ / ((N : ℝ) + 1)
  have hR : 0 < R := by unfold R; positivity
  have hNR : (N : ℝ) * R ≤ δ := by
    have he : ((N : ℝ) + 1) * R = δ := mul_div_cancel₀ _ (by positivity)
    linarith
  refine ⟨a - δ, a + δ, R, ⟨by linarith, by linarith⟩, hR, ?_⟩
  intro w ζ hζ z hz i
  have hmem : (ζ.re, z) ∈ closedBall (a, (0 : ℂ)) δ := by
    rw [mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, abs_le]
    exact ⟨⟨by linarith [hζ.1], by linarith [hζ.2]⟩, (mem_closedBall.mp hz).trans hNR⟩
  have hh : f (ζ.re, z) ∈ D.realTube (D.segmentCentre x u a) ε := hsub hmem
  simpa only [f, perturbedLine_re, Complex.ofReal_re] using hh i

private theorem exists_gap_bound {ι : Type*} [Finite ι] (g : ι → ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i, g i ≠ 0 → δ ≤ |g i| := by
  classical
  let S := {z ∈ Set.range (fun i => |g i|) | 0 < z}
  have hfin : S.Finite := (Set.finite_range _).subset (fun _ h => h.1)
  obtain ⟨δ, hδ, hmin⟩ := (insert 1 hfin.toFinset).exists_min_image id (Finset.insert_nonempty _ _)
  refine ⟨δ, ?_, fun i hi => hmin _ (Finset.mem_insert_of_mem (hfin.mem_toFinset.mpr
    ⟨Set.mem_range_self i, abs_pos.mpr hi⟩))⟩
  rw [Finset.mem_insert, hfin.mem_toFinset] at hδ
  rcases hδ with rfl | hδ
  · exact one_pos
  · exact hδ.2

/-- On a sufficiently narrow tube all omitted oriented same-label coordinate
factors at the specified integer levels have a uniform positive lower bound. -/
theorem exists_realTube_gap {α : Type*} (L : Fin D.k → α) (x : D.Centre) (J : Finset ℤ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s ∈ D.realTube x ε, ∀ n ∈ J, ∀ q : Fin b × Fin b,
      (D.slots q.1).1 < (D.slots q.2).1 → L (D.slots q.1).1 = L (D.slots q.2).1 →
      q ∉ D.alignedPairs (D.floorTop x) (D.realPairs x L) n →
        ε ≤ ‖s q.1 - s q.2 - (n : ℂ)‖ := by
  let g : J × (Fin b × Fin b) → ℝ := fun p =>
    (D.planeParameter x 0 p.2.1).re - (D.planeParameter x 0 p.2.2).re - p.1.val
  obtain ⟨δ, hδ, hb⟩ := exists_gap_bound g
  refine ⟨δ / 3, by positivity, ?_⟩
  intro s hs n hn q hlt he hq
  have hne : g (⟨n, hn⟩, q) ≠ 0 := by
    intro heq
    exact hq ((mem_alignedPairs_realPairs 0 _ _).mpr ⟨hlt, he, sub_eq_zero.mp heq⟩)
  have hbound := hb _ hne
  dsimp only [g] at hbound
  refine le_trans ?_ (Complex.abs_re_le_norm _)
  simp only [Complex.sub_re, Complex.intCast_re]
  have h₁ := abs_lt.mp (hs q.1)
  have h₂ := abs_lt.mp (hs q.2)
  rw [le_abs] at hbound ⊢
  rcases hbound with h | h
  · left; linarith
  · right; linarith

end Langlands.Global.GeneralLinearResidual.HeightIntervalChart
