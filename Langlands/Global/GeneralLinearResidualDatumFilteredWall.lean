import Langlands.Global.GeneralLinearResidualDatumWallRay

/-! # Contour shifts after removing all but one wall -/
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
variable {b : ℕ} {α : Type*} {L : Fin b → α} {j h k : Fin b} {p : ℝ}
local notation "Y" => (Fin b → ℝ)
local notation "Z" => (Fin b → ℂ)
local notation "P" => (Fin b × Fin b)

/-- Apply the same finite product of height differences to each coefficient. -/
def filteredBlocks {ι : Type*} (J : Finset P) (t : P → ℝ) (g : ι → Z → ℂ) (i : ι) (s : Z) : ℂ :=
  wallMultiplier J t s * g i s

theorem wallMultiplier_bounded (J : Finset P) (t : P → ℝ) (R : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s : Z, (∀ i, |(s i).re| ≤ R) → ‖wallMultiplier J t s‖ ≤ M := by
  refine ⟨∏ q ∈ J, (Real.exp ((R + R) * |t q|) + Real.exp (-t q)),
    Finset.prod_nonneg (fun _ _ => by positivity), fun s hs => ?_⟩
  rw [wallMultiplier, Complex.norm_prod]
  apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro q _
  refine (norm_sub_le _ _).trans ?_
  simp only [Complex.norm_exp, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, Complex.sub_re]
  gcongr
  apply (neg_le_abs _).trans
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (add_le_add (hs _) (hs _))) (abs_nonneg _)

namespace DatumGramContour
variable {F : Type} [Field F] [NumberField F] {a : ℕ} {d : Fin b → ℕ}
    {hd : ∑ i, (d i + 1) = a + 1} {C : DatumGramContour F a d hd} {hc : C.HasCorootChart}
    {B : HeightIntervalChart b} {x y : B.Centre} {g G : Fin C.l → (Fin b → ℂ) → ℂ}
    {f : (Fin b → ℝ) → ℂ} {J : Finset (Fin b × Fin b)} {t : Fin b × Fin b → ℝ}

theorem IsDominantNumerator.filtered (H : C.IsDominantNumerator g L G) (J : Finset P) (t : P → ℝ) :
    C.IsDominantNumerator (filteredBlocks J t g) L (filteredBlocks J t G) := by
  constructor
  · obtain ⟨U, hU, hu, hg⟩ := H.1
    have hd : Differentiable ℂ (wallMultiplier J t) := by unfold wallMultiplier; fun_prop
    refine ⟨U, hU, hu, fun i => ⟨hd.differentiableOn.mul (hg i).1, fun s hs hn => ?_⟩⟩
    unfold filteredBlocks
    rw [(hg i).2 s hs hn, mul_left_comm]
  · intro R
    obtain ⟨M, hm, hM⟩ := wallMultiplier_bounded J t R
    obtain ⟨A, N, ha, hg⟩ := H.2 R
    refine ⟨M * A, N, by positivity, fun s hs hr i => ?_⟩
    rw [filteredBlocks, norm_mul, mul_assoc]
    exact mul_le_mul (hM s hr) (hg s hs hr i) (norm_nonneg _) hm

theorem dominantEntry_filtered_zero (hc : C.HasCorootChart) (hJ : (j,h) ∈ J)
    (hg : ∀ v, B.planeParameter y v j - B.planeParameter y v h = 1) :
    C.dominantEntry hc L (filteredBlocks J t G) f j h B y = 0 := by
  have he (v) : wallMultiplier J t (B.planeParameter y v) = 0 := by
    apply Finset.prod_eq_zero hJ
    simp [hg]
  funext u w
  simp [dominantEntry, HeightIntervalChart.groupedEntry, groupedPlanePairing, blockSum,
    dominantResidue, filteredBlocks, he]

/-- On the retained wall the quotient by the cofactor agrees with a regular
family along the entire ordered segment to `x`. -/
theorem IsDominantNumerator.filtered_residue_segment (H : C.IsDominantNumerator g L G)
    (hy : IsDominantWall L j h (B.realSlots y)) (hx : Antitone (B.realSlots x)) (t : P → ℝ) :
    ∃ R, C.HasRegularPlaneSegment R x y ∧ ∀ i v, dominantResidue L j h
      (filteredBlocks ((dominantPairs L).erase (j,h)) t G i) (B.planeParameter y v) =
        R i (B.planeParameter y v) := by
  let A := ‖B.realSlots x‖ + ‖B.realSlots y‖
  obtain ⟨Q, M, hd, hm, hq, he⟩ := wallMultiplier_factor ((dominantPairs L).erase (j,h)) t A
  obtain ⟨U, ho, hu, hG⟩ := H.1
  obtain ⟨D, N, hD, hg⟩ := H.2 A
  refine ⟨fun i z => Q z * G i z, ⟨U, M * D, N, ho, by positivity,
    fun i => hd.differentiableOn.mul (hG i).1, ?_⟩, ?_⟩
  · rintro s ⟨u, v, hu', hv, huv, hh⟩
    have hr (i) : (s i).re = u * B.realSlots x i + v * B.realSlots y i := congrFun hh.symm i
    have ha : Antitone (fun i => (s i).re) := by
      intro i l hil
      dsimp only
      rw [hr, hr]
      exact add_le_add (mul_le_mul_of_nonneg_left (hx hil) hu')
        (mul_le_mul_of_nonneg_left (hy.1.antitone hil) hv)
    have hb (i) : |(s i).re| ≤ A := by
      rw [hr]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg hu']
        exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans (norm_le_pi_norm (B.realSlots x) i)
      · rw [abs_mul, abs_of_nonneg hv]
        exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans (norm_le_pi_norm (B.realSlots y) i)
    refine ⟨hu s ha, fun i => ?_⟩
    rw [norm_mul, mul_assoc]
    exact mul_le_mul (hq s hb) (hg s ha hb i) (norm_nonneg _) hm
  · intro i v
    obtain ⟨δ, hδ, hc⟩ := hy.cofactor_bound
    have hn := norm_pos_iff.mp (hδ.trans_le (hc _ (B.planeParameter_re_realSlots y v)))
    rw [dominantResidue, filteredBlocks, he, div_eq_iff hn]
    unfold dominantCofactor
    ring

theorem IsDominantNumerator.filtered_wallBound (H : C.IsDominantNumerator g L G)
    (hc : C.HasCorootChart) (hB : B.MatchesRanks d) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hs : HasCompactSupport f) (hy : IsDominantWall L j h (B.realSlots y))
    (h₀ : B.realSlots 0 = doubleOffsets j h) (hend : IsInteriorWallEnd j h k p) (t : P → ℝ) :
    C.dominantEntry hc L (filteredBlocks ((dominantPairs L).erase (j,h)) t G) f j h B y ∈
      gramWallBound k p := by
  obtain ⟨x, hx, hn, hb⟩ := hend.profile (mem_dominantPairs.mp hy.2.1).1 h₀
  obtain ⟨R, hr, he⟩ := H.filtered_residue_segment hy hx t
  have hm := groupedEntry_wallBound hc hB hf hs hr.left hn hb
  rw [← hr.entry_eq hc hB hf hs] at hm
  simpa only [dominantEntry, HeightIntervalChart.groupedEntry, blockSum, he] using hm

variable [CompactSpace (AdeleQuotient F)] {hb : 0 < b} {A η : ℝ} {X : ℕ → DatumCentreSpace d}
    {S : ∀ i, CuspidalOperatorRealization F (d i)} {v : (Fin b → ℝ) → (Fin b → ℝ) → ℂ}

theorem IsPathJump.filtered_wallBound
    {l : Fin b} {q : ↥((datumSingletonChart d hb).joinTargets (sourceLabels S) l)}
    (H : C.IsPathJump hc (filteredBlocks ((dominantPairs (sourceLabels S)).erase (j,h)) t g)
      (D := datumSingletonChart d hb) (sourceLabels S) X S f A η l q v)
    (hg : C.IsDominantNumerator g (sourceLabels S) G)
    (hX : (datumSingletonChart d hb).IsOrderedPath X A η)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f) (hend : IsInteriorWallEnd j h k p) :
    v ∈ gramWallBound k p := by
  obtain ⟨u, c, r, M, D, y, i, σ, _, he, hD, hJ, hC, _, _, rfl⟩ := H
  let w := D.raiseCentre y i (1 / 2)
  obtain ⟨z, hz, hw⟩ := dominantWall_of_crossingChart hX M q.property he hC
  have hzw : D.realSlots w = z := funext fun a =>
    (D.planeParameter_re_realSlots w 0 a).symm.trans ((hw 0).1 a)
  have hwall : IsDominantWall (sourceLabels S) l q.val (D.realSlots w) := hzw.symm ▸ hz
  rw [(hg.filtered _ t).joinedBlockEntry_eq hz (fun v => (hw v).1) hc hb (fun v => (hw v).2)]
  apply Submodule.smul_mem
  apply Submodule.smul_mem
  by_cases hpair : (l,q.val) = (j,h)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    have hm (a) : D.m a = (if a = i then 1 else 0) + 1 := hJ.2.2.2.1 a
    have h0 := HeightIntervalChart.realSlots_zero_of_wall
      (show D.m i = 2 by rw [hm, ite_eq_left rfl]) (fun a ha => by rw [hm, ite_eq_right ha])
      (fun a m ha => (hD.2 a).symm.trans ((congrArg (sourceLabels S ∘ σ) ha).trans (hD.2 m))) hwall
    exact hg.filtered_wallBound hc (D.matchesRanks_of_labels S hD) hf hs hwall h0 hend t
  · rw [dominantEntry_filtered_zero hc (Finset.mem_erase.mpr ⟨hpair, hz.2.1⟩) (fun v => (hw v).2)]
    exact Submodule.zero_mem _

theorem IsDominantNumerator.filtered_path_bound
    (H : C.IsDominantNumerator g (sourceLabels S) G) (hc : C.HasCorootChart)
    (hX : (datumSingletonChart d hb).IsOrderedPath X A η) (hη : η ≤ 1 / 2)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f)
    (hend : IsInteriorWallEnd j h k p) (t : P → ℝ) :
    (datumSingletonChart d hb).groupedEntry (X (b - 1))
      (C.blockSum hc f (filteredBlocks ((dominantPairs (sourceLabels S)).erase (j,h)) t g)) ∈
        gramWallBound k p := by
  let J := (dominantPairs (sourceLabels S)).erase (j,h)
  have hG := hasDominantBounds_iff.mpr ⟨_, H.filtered J t⟩
  have hm : (datumSingletonChart d hb).groupedEntry 0 (C.blockSum hc f (filteredBlocks J t g)) ∈
      gramWallBound k p := by
    apply groupedEntry_wallBound hc (HeightIntervalChart.datumSingletonChart_matches d hb) hf hs
      (hG.imaginary_plane hb)
    · simp [singleton_realSlots]
    · intro i
      simp [singleton_realSlots]
  apply (Submodule.sub_mem_iff_left _ hm).mp
  obtain ⟨U, hU, he⟩ := hG.path hc hb hX hη hf hs (show b - 1 < b by omega)
  rw [he]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun l _ =>
    (hU i l).filtered_wallBound H hX hf hs hend

end DatumGramContour
open DatumGramContour
variable {F : Type} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)]
    {a : ℕ} {d : Fin b → ℕ} {hd : ∑ i, (d i + 1) = a + 1}
    {S : ∀ i, CuspidalOperatorRealization F (d i)}
    {φ : AdelicGL F (a + 1) → ℂ} {s : Fin b → ℂ}

theorem HasDatumPacketEvaluation.not_sole_interior_pair
    (H : HasDatumPacketEvaluation d hd S φ s) (hend : IsInteriorWallEnd j h k p)
    (hp : matchedUnitPairs (sourceLabels S) s = {(j,h)}) : False := by
  have heq := H.sole_pair_endpoint hp hend
  have hb : 0 < b := (Nat.zero_le j.val).trans_lt j.isLt
  let J := (dominantPairs (sourceLabels S)).erase (j,h)
  obtain ⟨t, ht⟩ := exists_wallMultiplier_ne_zero (J := J) (s := s) (by
    intro q hq hgap
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hq
    have hm : q ∈ matchedUnitPairs (sourceLabels S) s := Finset.mem_filter.mpr ⟨hmem,hgap⟩
    exact hne (Finset.mem_singleton.mp (hp ▸ hm)))
  obtain ⟨hS, hφ, f, hf, hs, w, hw⟩ := H
  obtain ⟨C, hc, c, _, he⟩ := exists_initialPairing F a d hd hS hφ
  obtain ⟨g, R, hg⟩ := (cuspidalPairGrowth F).inversion hb hS hφ C hc
  obtain ⟨X, m, hX, _, hu, hinit⟩ := hg.initialPath hS hφ 2 (1 / 2) (by norm_num)
  obtain ⟨hint, hav⟩ := hinit f hf hs
  let D := datumSingletonChart d hb
  have hG := hasDominantBounds_iff.mpr ⟨_, hg.1.complete⟩
  let V := projectedDatumPacket F a d hd hS hφ hf hs
  have hpair : (fun u v => ⟪V u, V v⟫_ℂ) = ((c : ℂ) * (m : ℂ)) •
      D.groupedEntry (X (b - 1)) (C.blockSum hc f g) := by
    rw [mul_smul, ← hav, ← C.initialPairing_eq_averagedPairing hc hint]
    exact funext fun u => funext fun v => he _ hu hf hs u v
  have hy : Antitone (D.realSlots (X (b - 1))) := by
    rw [singleton_realSlots]; exact (hX.2 _).antitone
  have hyl (q) (hq : q ∈ dominantPairs (sourceLabels S)) :
      1 + 1 ≤ D.realSlots (X (b - 1)) q.1 - D.realSlots (X (b - 1)) q.2 := by
    have hlt := (mem_dominantPairs.mp hq).1
    rw [singleton_realSlots, show (1 : ℝ) + 1 = 2 by norm_num]
    exact ((hX.1.1 (b - 1)).1.1 _ _ hlt (by change q.1.val < b - 1; omega)).le
  have hpoly (I) (hi : I ⊆ J) (i) : IsPolynomiallyBoundedCoefficient (fun v =>
      wallMultiplier I t (D.planeParameter (X (b - 1)) v) * g i (D.planeParameter (X (b - 1)) v)) := by
    obtain ⟨G, hreg, hG'⟩ := hG.multiplier_segment one_pos hy hy
      (hi.trans (Finset.erase_subset _ _)) t (fun q h => hyl q (Finset.mem_sdiff.mp h).1) hyl
    simpa only [hG'] using hreg.left i
  obtain ⟨V', w', hw', hm⟩ := exists_gram_of_wallMultiplier hc
    (HeightIntervalChart.datumSingletonChart_matches d hb) hf hs ht hpoly w hw hpair
    (gramWallBound k p) gramWallBound_translate
    (hg.1.complete.filtered_path_bound hc hX le_rfl hf hs hend t)
  exact (strict_of_gramWallBound w' hw' hm).ne heq

/-- Even without ordering the real parts, every non-Speh evaluation of
length greater than one requires at least two matched unit gaps. -/
theorem HasDatumPacketEvaluation.speh_of_at_most_one_pair
    (H : HasDatumPacketEvaluation d hd S φ s) (hb : 1 < b)
    (hc : (matchedUnitPairs (sourceLabels S) s).card ≤ 1) :
    HasResidualSpehShape F d (datumNormTwists F S s) := by
  by_contra hn
  obtain ⟨j, h, hj, hl, hs, he⟩ := H.interior_resonance hb hn
  have hm : (j,h) ∈ matchedUnitPairs (sourceLabels S) s :=
    mem_matchedUnitPairs.mpr ⟨hj, hl, hs⟩
  have hp : matchedUnitPairs (sourceLabels S) s = {(j,h)} := by
    ext q
    rw [Finset.mem_singleton]
    exact ⟨fun hq => Finset.card_le_one.mp hc _ hq _ hm, fun hq => hq.symm ▸ hm⟩
  by_cases hmin : ∀ i, j ≤ i
  · have hmax : ¬ ∀ i, i ≤ h := fun hh => he ⟨hmin,hh⟩
    push Not at hmax
    exact H.not_sole_interior_pair (k := h) (p := -1) (Or.inr ⟨rfl,rfl,hmax⟩) hp
  · push Not at hmin
    exact H.not_sole_interior_pair (k := j) (p := 1) (Or.inl ⟨rfl,rfl,hmin⟩) hp

end Langlands.Global.GeneralLinearResidual
