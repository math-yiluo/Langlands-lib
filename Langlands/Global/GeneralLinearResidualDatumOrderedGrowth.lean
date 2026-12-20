import Langlands.Global.GeneralLinearResidualDatumGapGrowth

/-! # Ordered real profiles and the total packet exponent -/
noncomputable section
open MeasureTheory NumberField CategoryTheory AlgebraicGeometry Set Filter
open scoped InnerProductSpace ComplexConjugate Classical Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000
namespace Langlands.Global.GeneralLinearResidual
open GroupScheme GroupScheme.GeneralLinear AdelicGroupPoints GeneralLinearGroupPoints
open Langlands.Analysis Langlands.Automorphic Langlands.Unramified RestrictionSplitCentre
open Langlands.Automorphic.DiscreteHeckeIsolation
attribute [local instance] discreteHeckeGeneralLinearIsAffine discreteHeckeGeneralLinearLocallyOfFiniteType
variable {b : ℕ} {s : Fin b → ℂ} {α : Type*} {L : Fin b → α}
local notation "Y" => (Fin b → ℝ)
local notation "Z" => (Fin b → ℂ)

/-- A decreasing vector with gap at least one at each ordered equal-label pair. -/
def IsOrderedGapProfile (L : Fin b → α) (x : Y) : Prop :=
  Antitone x ∧ ∀ i j, i < j → L i = L j → 1 ≤ x i - x j

variable {F : Type} [Field F] [NumberField F] {a : ℕ} {d : Fin b → ℕ}
    {hd : ∑ i, (d i + 1) = a + 1}
namespace DatumGramContour
variable {C : DatumGramContour F a d hd} {g : Fin C.l → (Fin b → ℂ) → ℂ}

theorem HasDominantBounds.regular_segment (H : C.HasDominantBounds g L)
    {B : HeightIntervalChart b} {x y : B.Centre} {δ : ℝ} (hδ : 0 < δ)
    (hx : Antitone (B.realSlots x)) (hy : Antitone (B.realSlots y))
    (hxl : ∀ i j, i < j → L i = L j → 1 + δ ≤ B.realSlots x i - B.realSlots x j)
    (hyl : ∀ i j, i < j → L i = L j → 1 + δ ≤ B.realSlots y i - B.realSlots y j) :
    C.HasRegularPlaneSegment g x y := by
  let W := {s : Z | (fun i => (s i).re) ∈ segment ℝ (B.realSlots x) (B.realSlots y)}
  have hw (s : Z) (hs : s ∈ W) : Antitone (fun i => (s i).re) ∧
      (∀ i, |(s i).re| ≤ ‖B.realSlots x‖ + ‖B.realSlots y‖) ∧
      ∀ p ∈ dominantPairs L \ ∅, δ ≤ ‖s p.1 - s p.2 - 1‖ := by
    obtain ⟨u, v, hu, hv, he, hh⟩ := hs
    have hr (i) : (s i).re = u * B.realSlots x i + v * B.realSlots y i := congrFun hh.symm i
    refine ⟨fun i j hij => ?_, fun i => ?_, fun p hp => ?_⟩
    · dsimp only
      rw [hr, hr]
      exact add_le_add (mul_le_mul_of_nonneg_left (hx hij) hu) (mul_le_mul_of_nonneg_left (hy hij) hv)
    · rw [hr]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg hu]
        exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans (norm_le_pi_norm (B.realSlots x) i)
      · rw [abs_mul, abs_of_nonneg hv]
        exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans (norm_le_pi_norm (B.realSlots y) i)
    · obtain ⟨hl, hL⟩ := mem_dominantPairs.mp (Finset.mem_sdiff.mp hp).1
      apply le_trans _ (Complex.re_le_norm _)
      rw [Complex.sub_re, Complex.one_re, Complex.sub_re, hr, hr]
      linarith [mul_le_mul_of_nonneg_left (hxl _ _ hl hL) hu,
        mul_le_mul_of_nonneg_left (hyl _ _ hl hL) hv, congrArg (· * (1 + δ)) he]
  obtain ⟨U, R, A, N, ho, hU, ha, hR, hb⟩ := H.cancel (Finset.empty_subset _) hδ hw
  have he (i) (s) (hs : s ∈ U) : g i s = R i s := by
    simpa [coordinateDifferenceProduct] using ((hR i).2 s hs (by simp [coordinateDifferenceProduct])).symm
  refine ⟨U, A, N, ho, ha, fun i => (hR i).1.congr (he i), fun s hs => ⟨hU hs, fun i => ?_⟩⟩
  rw [he i s (hU hs)]
  exact hb s hs i

theorem singleton_realSlots (hb : 0 < b) (x : DatumCentreSpace d) :
    (datumSingletonChart d hb).realSlots x = x.val := funext fun i =>
  ((datumSingletonChart d hb).planeParameter_re_realSlots x 0 i).symm.trans (singleton_re hb x 0 i)

end DatumGramContour
open DatumGramContour
variable [CompactSpace (AdeleQuotient F)] {S : ∀ i, CuspidalOperatorRealization F (d i)}
    {φ : AdelicGL F (a + 1) → ℂ}

/-- Move the initial plane within the region where every potential pole
is strictly on the small-gap side of the plane, then approach its boundary. -/
theorem HasDatumPacketEvaluation.ordered_bound (H : HasDatumPacketEvaluation d hd S φ s)
    {x : Y} (hx : IsOrderedGapProfile (sourceLabels S) x) (k : Fin b) (p r : ℝ)
    (h : ∀ i, p * (x k - x i) ≤ r) : 2 * p * (s k).re ≤ r := by
  have hb : 0 < b := Nat.zero_le k.val |>.trans_lt k.isLt
  obtain ⟨hS, hφ, f, hf, hs, w, hp⟩ := H
  obtain ⟨C, hc, c, _, he⟩ := exists_initialPairing F a d hd hS hφ
  obtain ⟨g, R, hg⟩ := (cuspidalPairGrowth F).inversion hb hS hφ C hc
  have hl : Tendsto (fun q : ℝ => (1 + q) * r) (𝓝[>] 0) (𝓝 r) := by
    have hcont : Continuous (fun q : ℝ => (1 + q) * r) := by fun_prop
    simpa only [add_zero, one_mul] using (hcont.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  apply ge_of_tendsto hl
  filter_upwards [self_mem_nhdsWithin] with q hq
  have hq' : 0 < q := hq
  obtain ⟨X, m, hX, _, hu, hinit⟩ := hg.initialPath hS hφ (1 + q) 1 one_pos
  obtain ⟨hint, hav⟩ := hinit f hf hs
  let D := datumSingletonChart d hb
  let y := D.centreOfHeights (fun i => (1 + q) * x i)
  have hy (i j : Fin b) : D.realSlots y i - D.realSlots y j = (1 + q) * (x i - x j) := by
    rw [singleton_realSlots, mul_sub]
    exact D.centreOfHeights_sub _ i j
  have hya : Antitone (D.realSlots y) := fun i j hij => sub_nonneg.mp (by
    rw [hy]; exact mul_nonneg (by positivity) (sub_nonneg.mpr (hx.1 hij)))
  have hG := hasDominantBounds_iff.mpr ⟨_, hg.1.complete⟩
  have hreg : C.HasRegularPlaneSegment g (B := D) y (X (b - 1)) := by
    apply hG.regular_segment hq' hya
    · rw [singleton_realSlots]; exact (hX.2 _).antitone
    · intro i j hij hL
      rw [hy]
      exact le_mul_of_one_le_right (by positivity) (hx.2 i j hij hL)
    · intro i j hij _
      rw [singleton_realSlots]
      exact ((hX.1.1 (b - 1)).1.1 i j hij (by change i.val < b - 1; omega)).le
  let V := projectedDatumPacket F a d hd hS hφ hf hs
  have hpair : (fun u v => ⟪V u, V v⟫_ℂ) = (c : ℂ) • C.averagedPairing hc φ f (X (b - 1)) := by
    rw [← C.initialPairing_eq_averagedPairing hc hint]
    exact funext fun u => funext fun v => he _ hu hf hs u v
  apply slope_le_of_gramGrowth (v := V) w hp
  have hD := HeightIntervalChart.datumSingletonChart_matches d hb
  rw [hpair, hav, hreg.entry_eq hc hD hf hs]
  apply Submodule.smul_mem
  apply Submodule.smul_mem
  apply groupedEntry_growth hc hD hf hs hreg.left
  intro i
  rw [hy, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h _) (by positivity)

/-- An actual packet evaluation annihilates the diagonal direction in the
complex exponent, including its imaginary part. -/
theorem HasDatumPacketEvaluation.sum_eq_zero (H : HasDatumPacketEvaluation d hd S φ s) :
    ∑ i, s i = 0 := by
  by_cases hb : 0 < b
  · obtain ⟨_, _, A, hplane⟩ := H.planes
    have hz := sum_eq_zero_of_separated (d := d) (A := A) hb (fun u hu => (hplane u hu).1)
    have hsum (u x : DatumCentreSpace d) : ∑ i, datumCentrePoint d u x i = 0 := by
      simp only [datumCentrePoint, Finset.sum_add_distrib, ← Finset.sum_mul,
        ← Complex.ofReal_sum, hz, Complex.ofReal_zero, zero_mul, add_zero]
    obtain ⟨hS, hφ, f, hf, hs, w, hp⟩ := H
    obtain ⟨C, hc, c, _, he⟩ := exists_initialPairing F a d hd hS hφ
    obtain ⟨g, R, hg⟩ := (cuspidalPairGrowth F).inversion hb hS hφ C hc
    obtain ⟨X, _, _, _, hu, hinit⟩ := hg.initialPath hS hφ 0 1 one_pos
    obtain ⟨hint, _⟩ := hinit f hf hs
    let u := X (b - 1)
    let V := projectedDatumPacket F a d hd hS hφ hf hs
    have hpair : (fun y z => ⟪V y, V z⟫_ℂ) = (c : ℂ) • C.averagedPairing hc φ f u := by
      rw [← C.initialPairing_eq_averagedPairing hc hint]
      exact funext fun y => funext fun z => he _ hu hf hs y z
    by_contra hn
    obtain ⟨t, ht⟩ := heightShiftCharacter_separates (s := fun _ : Fin 1 => ∑ i, s i)
      (z := fun _ => 0) (fun e => hn (congrFun e 0))
    have hsep : HasSeparatingShift s (C.averagedPairing hc φ f u) := by
      refine ⟨fun _ => t 0, 1, ?_, Or.inl ?_⟩
      · simpa [heightShiftCharacter, Fintype.sum_unique, ← Finset.sum_mul] using ht
      · intro y z
        have hchar (x : DatumCentreSpace d) :
            heightShiftCharacter (fun _ => t 0) (datumCentrePoint d u x) = 1 := by
          simp [heightShiftCharacter, ← Finset.sum_mul, hsum]
        simp only [averagedPairing, weylHeightTest, heightShiftCharacter_add, Pi.mul_apply,
          hchar, mul_one, map_one, one_mul]
    apply of_mem_evaluatedGramSpan (v := V) w hp (A := False) _ (P := fun _ => False) (fun h => h.elim)
    rw [hpair]
    exact (hsep.smul _).mem _
  · have hb' : b = 0 := by omega
    subst b
    simp

end Langlands.Global.GeneralLinearResidual
