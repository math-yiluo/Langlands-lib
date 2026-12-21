import Langlands.Global.GeneralLinearResidualDatumFilteredGram

/-! # Growth bounds from the unit walls containing the evaluation -/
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

/-- A decreasing real profile with a unit gap required only at equal-label
pairs whose exponents have unit difference. -/
def IsMatchedGapProfile (L : Fin b → α) (s : Z) (x : Y) : Prop :=
  Antitone x ∧ ∀ i j, i < j → L i = L j → s i - s j = 1 → 1 ≤ x i - x j

variable {F : Type} [Field F] [NumberField F] {a : ℕ} {d : Fin b → ℕ}
    {hd : ∑ i, (d i + 1) = a + 1}
open DatumGramContour
variable [CompactSpace (AdeleQuotient F)] {S : ∀ i, CuspidalOperatorRealization F (d i)}
    {φ : AdelicGL F (a + 1) → ℂ}
local notation "GL" => groupScheme (Fin (a + 1)) (CommRingCat.of F)
local notation "E" => Lp ℂ 2 (normOneRationalQuotientHaarMeasure F GL)

theorem HasDatumPacketEvaluation.matched_bound (H : HasDatumPacketEvaluation d hd S φ s)
    {x : Y} (hx : IsMatchedGapProfile (sourceLabels S) s x) (k : Fin b) (p r : ℝ)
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
  let V := projectedDatumPacket F a d hd hS hφ hf hs
  have hpair : (fun u v => ⟪V u, V v⟫_ℂ) = ((c : ℂ) * (m : ℂ)) •
      D.groupedEntry (X (b - 1)) (C.blockSum hc f g) := by
    rw [mul_smul, ← hav, ← C.initialPairing_eq_averagedPairing hc hint]
    exact funext fun u => funext fun v => he _ hu hf hs u v
  have hD := HeightIntervalChart.datumSingletonChart_matches d hb
  suffices hv : ∃ (V' : Y → E) (w' : E), (∀ z, ⟪w', V' z⟫_ℂ = heightShiftCharacter z s) ∧
      (fun u v => ⟪V' u, V' v⟫_ℂ) ∈ gramGrowth k p ((1 + q) * r) by
    obtain ⟨V', w', hp', hG'⟩ := hv
    exact slope_le_of_gramGrowth w' hp' hG'
  refine hG.exists_gram_of_segment hc hD hf hs hq' hya ?_ ?_ ?_ w hp hpair _ ?_ ?_
  · rw [singleton_realSlots]; exact (hX.2 _).antitone
  · intro a ha hgap
    obtain ⟨hlt, hL⟩ := mem_dominantPairs.mp ha
    rw [hy]
    exact le_mul_of_one_le_right (by positivity) (hx.2 _ _ hlt hL hgap)
  · intro a ha
    have hlt := (mem_dominantPairs.mp ha).1
    rw [singleton_realSlots]
    exact ((hX.1.1 (b - 1)).1.1 _ _ hlt (by change a.1.val < b - 1; omega)).le
  · intro A hA t
    simpa only [add_zero] using gramGrowth_translate hA 0 t
  · intro G hreg
    apply groupedEntry_growth hc hD hf hs hreg.left
    intro i
    rw [hy, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h _) (by positivity)

/-- A missing adjacent unit difference permits a profile with one step removed. -/
theorem exists_shorter_matched_profile (L : Fin b → α) {u v : Fin b}
    (huv : u.val + 1 = v.val) (h : s u - s v ≠ 1) :
    ∃ x : Y, IsMatchedGapProfile L s x ∧ ∀ i j, x i - x j ≤ (b : ℝ) - 2 := by
  let t (i : Fin b) := if i.val ≤ u.val then i.val else i.val - 1
  have hle (i j : Fin b) (hij : i ≤ j) : t i ≤ t j := by unfold t; split_ifs <;> omega
  have hlt (i j : Fin b) (hij : i < j) (he : s i - s j = 1) : t i + 1 ≤ t j := by
    by_contra hn
    have h' : i = u ∧ j = v := by unfold t at hn; split_ifs at hn <;> omega
    exact h (h'.1 ▸ h'.2 ▸ he)
  refine ⟨fun i => -(t i : ℝ), ⟨fun i j hij => neg_le_neg (by exact_mod_cast hle i j hij), ?_⟩, ?_⟩
  · intro i j hij _ he
    have ht : (t i : ℝ) + 1 ≤ t j := by exact_mod_cast hlt i j hij he
    linarith
  · intro i j
    have ht : t j + 2 ≤ b := by unfold t; split <;> omega
    have ht' : (t j : ℝ) + 2 ≤ b := by exact_mod_cast ht
    linarith [Nat.cast_nonneg (α := ℝ) (t i)]

theorem eq_interval_of_unit_gaps (h₀ : ∑ i, s i = 0)
    (h : ∀ i j : Fin b, i.val + 1 = j.val → s i - s j = 1) :
    s = fun i => (intervalExponent b i : ℂ) := by
  funext k
  let z : Fin b := ⟨0, Nat.zero_le k.val |>.trans_lt k.isLt⟩
  let c := s z - (intervalExponent b z : ℂ)
  have hc (i : Fin b) : s i - (intervalExponent b i : ℂ) = c := by
    obtain ⟨i, hi⟩ := i
    induction i with
    | zero => rfl
    | succ i ih =>
      have h' := h ⟨i, by omega⟩ ⟨i+1, hi⟩ rfl
      have he := ih (by omega)
      simp only [intervalExponent, Nat.cast_add, Nat.cast_one, Complex.ofReal_sub, Complex.ofReal_add,
        Complex.ofReal_natCast, Complex.ofReal_one] at he ⊢
      linear_combination he - h'
  have hz : (b : ℂ) * c = 0 := by
    simpa only [Finset.sum_sub_distrib, h₀, ← Complex.ofReal_sum, sum_intervalExponent,
      Complex.ofReal_zero, sub_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      using (Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hc i)).symm
  have hb : (b : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt ((Nat.zero_le k.val).trans_lt k.isLt))
  exact sub_eq_zero.mp ((hc k).trans ((mul_eq_zero.mp hz).resolve_left hb))

theorem HasDatumPacketEvaluation.interval_of_large (H : HasDatumPacketEvaluation d hd S φ s)
    (k : Fin b) (hk : (b : ℝ) - 2 < 2 * |(s k).re|) :
    s = fun i => (intervalExponent b i : ℂ) := by
  apply eq_interval_of_unit_gaps H.sum_eq_zero
  intro u v huv
  by_contra hn
  obtain ⟨x, hx, h⟩ := exists_shorter_matched_profile (sourceLabels S) huv hn
  have hl := H.matched_bound hx k 1 (b - 2 : ℝ) (fun i => by simpa using h k i)
  have hr := H.matched_bound hx k (-1) (b - 2 : ℝ) (fun i => by linarith [h i k])
  rcases le_total 0 (s k).re with ha | ha
  · rw [abs_of_nonneg ha] at hk
    linarith
  · rw [abs_of_nonpos ha] at hk
    linarith

theorem HasDatumPacketEvaluation.speh_of_large (H : HasDatumPacketEvaluation d hd S φ s)
    (hb : 1 < b) (k : Fin b) (hk : (b : ℝ) - 2 < 2 * |(s k).re|) :
    HasResidualSpehShape F d (datumNormTwists F S s) :=
  H.speh_of_interval hb (Equiv.refl _) (H.interval_of_large k hk)

end Langlands.Global.GeneralLinearResidual
