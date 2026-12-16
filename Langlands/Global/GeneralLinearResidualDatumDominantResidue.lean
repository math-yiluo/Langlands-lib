import Langlands.Global.GeneralLinearResidualDatumDominantExpansion

/-! # The first residues of a cleared coefficient on the dominant chamber -/
noncomputable section
open Filter Langlands.Analysis MeasureTheory Set NumberField
open scoped Topology
open Langlands.Automorphic Langlands.Automorphic.DiscreteHeckeIsolation
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Langlands.Global.GeneralLinearResidual
variable {b : ℕ} {d : Fin b → ℕ} {α : Type*} {L : Fin b → α} {j h : Fin b}
local notation "Z" => (Fin b → ℂ)

/-- The real base is strictly ordered and has exactly one ordered gap of one
among pairs with equal labels. -/
def IsDominantWall (L : Fin b → α) (j h : Fin b) (x : Fin b → ℝ) : Prop :=
  StrictAnti x ∧ (j, h) ∈ dominantPairs L ∧ x j - x h = 1 ∧
    ∀ p ∈ dominantPairs L, x p.1 - x p.2 = 1 → p = (j, h)

section Geometry
private theorem crossing_mem_segment {E : HeightIntervalChart b} {x : E.Centre}
    {u : IntervalCentreEuclideanSpace E.m E.d} {j h : Fin E.k} {c r : ℝ}
    (M : E.IsSingletonSegment x u j c r) (hjh : j < h) :
    E.segmentCentre x u (E.crossingTime x j c h) ∈ segment ℝ x (E.segmentCentre x u r) := by
  have ha := M.interior hjh
  rw [segment_eq_image']
  refine ⟨E.crossingTime x j c h / r, ⟨div_nonneg ha.1.le M.hr.le, (div_le_one M.hr).mpr ha.2.le⟩, ?_⟩
  simp only [HeightIntervalChart.segmentCentre, add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ M.hr.ne']

theorem HeightIntervalChart.IsSingletonSegment.crossingParameter_re_gap
    {E : HeightIntervalChart b} {x : E.Centre}
    {u : IntervalCentreEuclideanSpace E.m E.d} {j h : Fin E.k} {c r : ℝ}
    (M : E.IsSingletonSegment x u j c r) (hjh : j < h) (v : IntervalCentreEuclideanSpace E.m E.d) :
    (∀ i, (E.crossingParameter x M.hu j h c v i).re =
      (E.planeParameter (E.segmentCentre x u (E.crossingTime x j c h)) 0 i).re) ∧
    E.singletonGap j h (E.crossingParameter x M.hu j h c v) = 0 := by
  let w := ((unitLineCoordinates u M.hu).symm v).1
  let ζ := singletonLinePole E.hm x j c h w
  constructor
  · intro i
    have hh := E.perturbedLine_re x u w ζ 0 i
    simp only [HeightIntervalChart.perturbedLine, zero_smul, add_zero, Complex.zero_re, zero_mul,
      show ζ.re = E.crossingTime x j c h by
        simp only [ζ, HeightIntervalChart.crossingTime, singletonLinePole_re]] at hh
    exact hh
  · change E.singletonGap j h (E.lineParameter x u w ζ) = 0
    rw [HeightIntervalChart.singletonGap_lineParameter,
      singletonLineFactor_eq_mul_sub _ _ _ M.hj M.hc.ne' (M.hdir h hjh.ne')]
    simp only [ζ, sub_self, mul_zero]

variable {hb : 0 < b} {x : DatumCentreSpace d}
    {u : IntervalCentreEuclideanSpace (datumSingletonChart d hb).m (datumSingletonChart d hb).d}
    {c r : ℝ} {X : ℕ → DatumCentreSpace d} {A η : ℝ}
local notation "D" => datumSingletonChart d hb

/-- Separation of stationary slots prevents simultaneous crossings. -/
theorem dominantWall_of_segment (M : (D).IsSingletonSegment x u j c r)
    (ht : h ∈ (D).joinTargets L j)
    (ho : StrictAnti ((D).segmentCentre x u ((D).crossingTime x j c h)).val) :
    IsDominantWall L j h ((D).segmentCentre x u ((D).crossingTime x j c h)).val := by
  let a := (D).crossingTime x j c h
  let y := (D).segmentCentre x u a
  have hjh := HeightIntervalChart.mem_joinTargets.mp ht
  have ha : a ∈ Icc 0 r := Ioo_subset_Icc_self (M.interior hjh.1)
  obtain ⟨hp, hn⟩ := (M.pole_iff (L := L) ha (j, h)).mpr ⟨rfl, ht, rfl⟩
  have hg := (HeightIntervalChart.realPairs_singleton_pole_iff hp M.hj).mp hn
  refine ⟨ho, mem_dominantPairs.mpr hjh, ?_, ?_⟩
  · change y.val j - y.val h = ((1 : ℕ) + (1 : ℝ)) / 2 at hg
    exact hg.trans (by norm_num)
  rintro ⟨i,k⟩ hik he
  obtain ⟨hlt, heq⟩ := mem_dominantPairs.mp hik
  change y.val i - y.val k = 1 at he
  have hp' : (i,k) ∈ (D).realPairs y L := by
    apply HeightIntervalChart.mem_realPairs_of_int hlt heq (n := 1)
    simp [HeightIntervalChart.realTop, datumSingletonChart, he]
  have hn' := (HeightIntervalChart.realPairs_singleton_pole_iff hp' rfl).mpr
    (he.trans (by change (1 : ℝ) = ((1 : ℕ) + (1 : ℝ)) / 2; norm_num))
  obtain ⟨hi, _, hk⟩ := (M.pole_iff (L := L) ha (i,k)).mp ⟨hp', hn'⟩
  exact Prod.ext hi (M.hsep.injOn_crossingTime j M.hc.ne' (mem_univ _) (mem_univ _) hk)

/-- Every point of a shorter crossing chart has the same real base on the
isolated wall and lies on its complex hyperplane. -/
theorem dominantWall_of_crossingChart (hX : (D).IsOrderedPath X A η)
    (M : (D).IsSingletonSegment (X j.val) u j c r) (ht : h ∈ (D).joinTargets L j)
    (he : X (j.val + 1) = (D).segmentCentre (X j.val) u r)
    {B : HeightIntervalChart b} {y : B.Centre} {hr : (D).d j = (D).d h}
    (hB : (D).IsCrossingChart (X j.val) M.hu hr c B y) :
    ∃ z : Fin b → ℝ, IsDominantWall L j h z ∧
      ∀ v, (∀ i, (B.planeParameter y v i).re = z i) ∧
        B.planeParameter y v j - B.planeParameter y v h = 1 := by
  let a := (D).crossingTime (X j.val) j c h
  let z := (D).segmentCentre (X j.val) u a
  have hjh := (HeightIntervalChart.mem_joinTargets.mp ht).1
  have hz : z ∈ segment ℝ (X j.val) (X (j.val + 1)) := by
    rw [he]
    exact crossing_mem_segment M hjh
  refine ⟨z.val, dominantWall_of_segment M ht (hX.strictAnti_segment _ _ hz), ?_⟩
  obtain ⟨e, he'⟩ := hB.2
  intro v
  rw [← he' v]
  obtain ⟨hre, hgap⟩ := M.crossingParameter_re_gap hjh (e v)
  exact ⟨fun i => (hre i).trans (singleton_re (d := d) hb z 0 i), sub_eq_zero.mp hgap⟩

end Geometry

/-- Delete the vanishing factor from the product clearing the coefficients. -/
def dominantCofactor (L : Fin b → α) (j h : Fin b) : Z → ℂ :=
  coordinateDifferenceProduct ((dominantPairs L).erase (j,h)) 1

/-- The quotient on the isolated wall for a cleared numerator `G`. -/
def dominantResidue (L : Fin b → α) (j h : Fin b) (G : Z → ℂ) (s : Z) : ℂ :=
  G s / dominantCofactor L j h s

variable {z : Fin b → ℝ} {s : Fin b → ℂ}

theorem IsDominantWall.cofactor_bound (H : IsDominantWall L j h z) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : Z, (∀ i, (s i).re = z i) → δ ≤ ‖dominantCofactor L j h s‖ := by
  let J := (dominantPairs L).erase (j,h)
  let δ := fun p : Fin b × Fin b => |z p.1 - z p.2 - 1|
  refine ⟨∏ p ∈ J, δ p, Finset.prod_pos ?_, ?_⟩
  · intro p hp
    obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hp
    exact abs_pos.mpr (sub_ne_zero.mpr fun he => hne (H.2.2.2 p hm he))
  intro s hs
  rw [dominantCofactor, coordinateDifferenceProduct, Complex.norm_prod]
  apply Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
  intro p _
  simpa only [δ, Complex.sub_re, Complex.one_re, hs] using Complex.abs_re_le_norm (s p.1 - s p.2 - 1)

theorem IsDominantWall.tendsto_residue (H : IsDominantWall L j h z) (hb : 0 < b)
    (hs : ∀ i, (s i).re = z i) (hgap : s j - s h = 1) {G g : Z → ℂ}
    (hG : ContinuousAt G s) (he : ∀ᶠ t in 𝓝 s, coordinateDifferenceProduct (dominantPairs L) 1 t ≠ 0 →
      G t = coordinateDifferenceProduct (dominantPairs L) 1 t * g t) :
    let D := datumSingletonChart d hb
    Tendsto (fun w : ℂ => D.singletonGap j h (s + w • D.blockDirection) * g (s + w • D.blockDirection))
      (𝓝[≠] 0) (𝓝 (dominantResidue L j h G s)) := by
  let D := datumSingletonChart d hb
  let p := fun w : ℂ => s + w • D.blockDirection
  have ht : Tendsto p (𝓝[≠] 0) (𝓝 s) := by
    have hh : Continuous p := by unfold p; fun_prop
    simpa [p] using (hh.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))
  obtain ⟨δ, hδ, hbound⟩ := H.cofactor_bound
  have hne := norm_pos_iff.mp (hδ.trans_le (hbound s hs))
  have hcont : Continuous (dominantCofactor L j h) := by
    unfold dominantCofactor coordinateDifferenceProduct
    fun_prop
  have hQ := (hcont.tendsto s).comp ht
  refine ((hG.tendsto.comp ht).div hQ hne).congr' ?_
  have hjh : (j.val : ℂ) ≠ (h.val : ℂ) := by
    exact_mod_cast (show j.val < h.val from (mem_dominantPairs.mp H.2.1).1).ne
  filter_upwards [ht.eventually he, hQ.eventually (eventually_ne_nhds hne),
    self_mem_nhdsWithin] with w hw hq hw0
  change dominantCofactor L j h (p w) ≠ 0 at hq
  have hfactor : D.singletonGap j h (p w) = w * ((j.val : ℂ) - h.val) := by
    change (s j + w * (j.val : ℂ)) - (s h + w * (h.val : ℂ)) - 1 = _
    linear_combination hgap
  have hp : coordinateDifferenceProduct (dominantPairs L) 1 (p w) =
      dominantCofactor L j h (p w) * D.singletonGap j h (p w) :=
    (Finset.prod_erase_mul _ (fun q : Fin b × Fin b => p w q.1 - p w q.2 - 1) H.2.1).symm
  change G (p w) / dominantCofactor L j h (p w) = D.singletonGap j h (p w) * g (p w)
  rw [hw (by rw [hp, hfactor]; exact mul_ne_zero hq (mul_ne_zero hw0 (sub_ne_zero.mpr hjh))),
    hp, mul_assoc, mul_div_cancel_left₀ _ hq]

end Langlands.Global.GeneralLinearResidual
