import Langlands.Global.GeneralLinearResidualDatumFilteredWall

/-! # A residue with a separated prefix and one retained suffix wall -/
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
open private HeightIntervalChart.profile_of_offsets from Langlands.Global.GeneralLinearResidualDatumWallProfile

/-- The ordered profile has room to move the suffix while keeping every
ordered gap starting in its complement at least two. -/
def HasSeparatedPrefix (k : Fin b) (z : Y) : Prop :=
  ∀ i l : Fin b, i < k → i < l → 2 ≤ z i - z l

namespace HeightIntervalChart
variable {B : HeightIntervalChart b}

theorem suffix_profile (hk : ∃ i, i < k) (hkj : k ≤ j) (hjh : j < h)
    (hB : B.realSlots 0 = doubleOffsets j h) :
    ∃ x : B.Centre, Antitone (B.realSlots x) ∧ B.realSlots x k ≤ 0 ∧
      (∀ i, B.realSlots x k - B.realSlots x i ≤ 1) ∧ HasSeparatedPrefix k (B.realSlots x) := by
  let M := (∑ i, ((B.m i * B.d i : ℕ) : ℝ)) * 2 + 1
  have hM : 1 ≤ M := by unfold M; exact le_add_of_nonneg_left (by positivity)
  let z (i : Fin b) := if i < k then M + 2 * ((k.val : ℝ) - i.val) else
    if i = j ∨ i = h then 0 else if h < i then -(1 / 2 : ℝ) else 1 / 2
  have hgap (i l : Fin b) (hil : i < l) : (i.val : ℝ) + 1 ≤ l.val := by exact_mod_cast hil
  have hz (i : Fin b) : -1 ≤ 1 * z i := by
    unfold z
    split_ifs with hi <;> first | linarith | linarith [hgap i k hi]
  obtain ⟨l, hl⟩ := hk
  have hlM : M ≤ 1 * z l := by
    rw [one_mul]
    unfold z
    rw [ite_eq_left hl]
    linarith [hgap l k hl]
  obtain ⟨x,c,hc,hx⟩ := HeightIntervalChart.profile_of_offsets (p := 1) hB z
    (by simp [z, hkj.not_gt, (hkj.trans hjh.le).not_gt]) hz ⟨l, hlM⟩
  have hlarge (i) (hi : i < k) : B.realSlots x i = M + 2 * ((k.val : ℝ) - i.val) - c := by
    simp [hx, doubleOffsets, z, hi, (hi.trans_le hkj).ne, ((hi.trans_le hkj).trans hjh).ne]
  have hsmall (i) (hi : k ≤ i) : B.realSlots x i = (if i < h then 1 / 2 else -(1 / 2)) - c := by
    rw [hx]
    unfold z doubleOffsets
    split_ifs <;> first | omega | norm_num
  have hp : HasSeparatedPrefix k (B.realSlots x) := by
    intro i a hi ha
    rw [hlarge i hi]
    rcases lt_or_ge a k with h|h
    · rw [hlarge a h]; linarith [hgap i a ha]
    · rw [hsmall a h]; split_ifs <;> linarith [hgap i k hi]
  have hm : Antitone (B.realSlots x) := by
    intro i a hia
    rcases hia.eq_or_lt with rfl | hlt
    · exact le_rfl
    rcases lt_or_ge i k with hi|hi
    · linarith [hp i a hi hlt]
    rw [hsmall i hi, hsmall a (hi.trans hia)]
    split_ifs <;> first | omega | linarith
  refine ⟨x,hm,?_,?_,hp⟩
  · rw [hsmall k le_rfl]; split_ifs <;> linarith
  · intro i
    rcases le_total i k with hi|hi
    · linarith [hm hi]
    rw [hsmall k le_rfl, hsmall i hi]
    split_ifs <;> linarith

end HeightIntervalChart

/-- All equal-label pairs starting in the suffix except the retained pair. -/
def suffixFilter (L : Fin b → α) (k j h : Fin b) : Finset P :=
  ((dominantPairs L).erase (j,h)).filter fun p => k ≤ p.1

namespace DatumGramContour
variable {F : Type} [Field F] [NumberField F] {a : ℕ} {d : Fin b → ℕ}
    {hd : ∑ i, (d i + 1) = a + 1} {C : DatumGramContour F a d hd}
    {B : HeightIntervalChart b} {x y : B.Centre} {g G : Fin C.l → (Fin b → ℂ) → ℂ}
    {f : (Fin b → ℝ) → ℂ}

theorem IsDominantNumerator.suffix_residue_segment (H : C.IsDominantNumerator g L G)
    (hy : IsDominantWall L j h (B.realSlots y)) (hx : Antitone (B.realSlots x))
    (hxp : HasSeparatedPrefix k (B.realSlots x)) (hyp : HasSeparatedPrefix k (B.realSlots y))
    (t : P → ℝ) :
    ∃ R, C.HasRegularPlaneSegment R x y ∧ ∀ i v, dominantResidue L j h
      (filteredBlocks (suffixFilter L k j h) t G i) (B.planeParameter y v) =
        R i (B.planeParameter y v) := by
  let J := suffixFilter L k j h
  let K := (dominantPairs L).erase (j,h) \ J
  let D := coordinateDifferenceProduct K 1
  have hsub : J ⊆ (dominantPairs L).erase (j,h) := Finset.filter_subset _ _
  have hdD : Differentiable ℂ D := by unfold D coordinateDifferenceProduct; fun_prop
  let A := ‖B.realSlots x‖ + ‖B.realSlots y‖
  obtain ⟨Q, M, hd, hm, hq, he⟩ := wallMultiplier_factor J t A
  obtain ⟨U, ho, hu, hG⟩ := H.1
  obtain ⟨C₀, N, hC₀, hg⟩ := H.2 A
  have hD (s : Z) (hh : (fun i => (s i).re) ∈ segment ℝ (B.realSlots x) (B.realSlots y)) :
      1 ≤ ‖D s‖ := by
    obtain ⟨u, v, hu', hv, huv, hh⟩ := hh
    have hr (i) : (s i).re = u * B.realSlots x i + v * B.realSlots y i := congrFun hh.symm i
    unfold D coordinateDifferenceProduct
    rw [Complex.norm_prod]
    apply Finset.one_le_prod₀
    intro p hp
    obtain ⟨hp', hn⟩ := Finset.mem_sdiff.mp hp
    have hlt := (mem_dominantPairs.mp (Finset.mem_erase.mp hp').2).1
    have hi : p.1 < k := lt_of_not_ge fun h => hn (Finset.mem_filter.mpr ⟨hp', h⟩)
    apply le_trans _ (Complex.re_le_norm _)
    rw [Complex.sub_re, Complex.one_re, Complex.sub_re, hr, hr]
    linarith [mul_le_mul_of_nonneg_left (hxp _ _ hi hlt) hu',
      mul_le_mul_of_nonneg_left (hyp _ _ hi hlt) hv]
  refine ⟨fun i z => Q z * G i z / D z, ⟨U ∩ {s | D s ≠ 0}, M * C₀, N,
    ho.inter (isOpen_ne_fun hdD.continuous continuous_const), by positivity, ?_, ?_⟩, ?_⟩
  · intro i
    change DifferentiableOn ℂ ((Q * G i) / D) _
    rw [div_eq_mul_inv]
    exact (hd.differentiableOn.mul ((hG i).1.mono inter_subset_left)).mul
      (hdD.differentiableOn.inv (fun _ h => h.2))
  · rintro s hs
    have hD' := hD s hs
    obtain ⟨u, v, hu', hv, huv, hh⟩ := hs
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
    refine ⟨⟨hu s ha, norm_pos_iff.mp (one_pos.trans_le hD')⟩, fun i => ?_⟩
    rw [norm_div]
    apply (div_le_self (norm_nonneg _) hD').trans
    rw [norm_mul, mul_assoc]
    exact mul_le_mul (hq s hb) (hg s ha hb i) (norm_nonneg _) hm
  · intro i v
    let z := B.planeParameter y v
    obtain ⟨δ,hδ,hc⟩ := hy.cofactor_bound
    have hn := norm_pos_iff.mp (hδ.trans_le (hc z (B.planeParameter_re_realSlots y v)))
    have heq : dominantCofactor L j h z = D z * coordinateDifferenceProduct J 1 z :=
      (Finset.prod_sdiff hsub).symm
    have hn' : D z ≠ 0 := left_ne_zero_of_mul (heq ▸ hn)
    change wallMultiplier J t z * G i z / dominantCofactor L j h z = Q z * G i z / D z
    rw [div_eq_div_iff hn hn', he, heq]
    ring

theorem IsDominantNumerator.suffix_wallBound (H : C.IsDominantNumerator g L G)
    (hc : C.HasCorootChart) (hB : B.MatchesRanks d) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hs : HasCompactSupport f) (hy : IsDominantWall L j h (B.realSlots y))
    (h₀ : B.realSlots 0 = doubleOffsets j h) (hk : ∃ i, i < k) (hkj : k ≤ j)
    (hyp : HasSeparatedPrefix k (B.realSlots y)) (t : P → ℝ) :
    C.dominantEntry hc L (filteredBlocks (suffixFilter L k j h) t G) f j h B y ∈
      gramWallBound k 1 := by
  obtain ⟨x,hx,hn,hb,hxp⟩ := HeightIntervalChart.suffix_profile hk hkj
    (mem_dominantPairs.mp hy.2.1).1 h₀
  obtain ⟨R,hr,he⟩ := H.suffix_residue_segment hy hx hxp hyp t
  have hm := groupedEntry_wallBound hc hB hf hs hr.left (p := 1)
    (by simpa using hn) (fun i => by simpa using hb i)
  rw [← hr.entry_eq hc hB hf hs] at hm
  simpa only [dominantEntry, HeightIntervalChart.groupedEntry, blockSum, he] using hm

end DatumGramContour
end Langlands.Global.GeneralLinearResidual
