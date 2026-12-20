import Langlands.Global.GeneralLinearResidualEqualRanks
import Langlands.Global.GeneralLinearResidualGramDifferences

/-! # Unit gaps forced by a packet evaluation -/
noncomputable section
open MeasureTheory NumberField CategoryTheory AlgebraicGeometry
open scoped InnerProductSpace ComplexConjugate Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000
namespace Langlands.Global.GeneralLinearResidual
open GroupScheme GroupScheme.GeneralLinear AdelicGroupPoints GeneralLinearGroupPoints
open Langlands.Analysis Langlands.Automorphic Langlands.Unramified RestrictionSplitCentre
open Langlands.Automorphic.DiscreteHeckeIsolation
open CuspidalPairPoles (IsTrivialOnSplitCentre)
attribute [local instance] discreteHeckeGeneralLinearIsAffine discreteHeckeGeneralLinearLocallyOfFiniteType
variable {b : ℕ} {s : Fin b → ℂ}
local notation "Y" => (Fin b → ℝ)
local notation "Z" => (Fin b → ℂ)

/-- An ordered pair of identical source labels with a unit spectral gap. -/
def HasDatumResonance {α : Type*} (L : Fin b → α) (s : Z) : Prop :=
  ∃ j h, j < h ∧ L j = L h ∧ s j - s h = 1

theorem heightShiftCharacter_pair (j h : Fin b) (t : ℝ) (z : Z) :
    heightShiftCharacter (Pi.single j t - Pi.single h t) z = Complex.exp (-((z j - z h) * t)) := by
  simp [heightShiftCharacter, Pi.single_apply, apply_ite Complex.ofReal, mul_ite, mul_sub,
    Finset.sum_sub_distrib, sub_mul]

theorem exists_pair_shift {j h : Fin b} {q : ℂ} (hn : s j - s h ≠ q) :
    ∃ u : Y, ∃ c : ℂ, heightShiftCharacter u s ≠ c ∧
      ∀ z : Z, z j - z h = q → heightShiftCharacter u z = c := by
  obtain ⟨v, hv⟩ := heightShiftCharacter_separates (s := fun _ : Fin 1 => s j - s h)
    (z := fun _ => q) (fun he => hn (congrFun he 0))
  refine ⟨Pi.single j (v 0) - Pi.single h (v 0), Complex.exp (-(q * v 0)), ?_, ?_⟩
  · rw [heightShiftCharacter_pair]
    simpa [heightShiftCharacter, Fintype.sum_unique] using hv
  · intro z hz
    rw [heightShiftCharacter_pair, hz]

variable {F : Type} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)]
    {a : ℕ} {d : Fin b → ℕ} {hd : ∑ i, (d i + 1) = a + 1}
    {S : ∀ i, CuspidalOperatorRealization F (d i)} {φ : AdelicGL F (a + 1) → ℂ}
namespace DatumGramContour
variable {C : DatumGramContour F a d hd} {hc : C.HasCorootChart} {hb : 0 < b}
    {g R : Fin C.l → (Fin b → ℂ) → ℂ} {f : (Fin b → ℝ) → ℂ}
    {A η : ℝ} {X : ℕ → DatumCentreSpace d} {j : Fin b}
    {v : (Fin b → ℝ) → (Fin b → ℝ) → ℂ}

/-- A jump on a different wall is separated in its first argument, without
any regularity requirement on the individual residue coefficients. -/
theorem IsPathJump.separating
    {k : ↥((datumSingletonChart d hb).joinTargets (sourceLabels S) j)}
    (H : C.IsPathJump hc g (D := datumSingletonChart d hb) (sourceLabels S) X S f A η j k v)
    (hX : (datumSingletonChart d hb).IsOrderedPath X A η) (hn : s j - s k.val ≠ 1) :
    HasSeparatingShift s v := by
  obtain ⟨u, c, r, M, D, y, i, σ, _, he, _, _, hC, _, _, rfl⟩ := H
  obtain ⟨_, _, hw⟩ := dominantWall_of_crossingChart hX M k.property he hC
  obtain ⟨p, q, hq, hp⟩ := exists_pair_shift hn
  unfold joinedBlockEntry
  apply HasSeparatingShift.smul
  apply HasSeparatingShift.smul
  refine ⟨p, q, hq, Or.inl ?_⟩
  intro x z
  unfold HeightIntervalChart.groupedEntry groupedPlanePairing
  rw [← map_mul, ← integral_const_mul]
  apply congrArg (conj : ℂ → ℂ)
  apply integral_congr_ae
  filter_upwards with t
  unfold blockSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [weylHeightTest, heightShiftCharacter_add, Pi.mul_apply, hp _ (hw t).2]
  ring

end DatumGramContour
open DatumGramContour

/-- At a prescribed exponential, only jumps on walls containing that
exponent need to be controlled. -/
theorem HasDatumPacketEvaluation.of_resonant_jumps (H : HasDatumPacketEvaluation d hd S φ s)
    (hb : 1 < b) {B : Prop} {P : Z → Prop}
    (hB : B → ∀ e : Equiv.Perm (Fin b), P (fun i => (intervalExponent b (e i) : ℂ)))
    (hj : ∀ (C : DatumGramContour F a d hd) (hc : C.HasCorootChart) (hb' : 0 < b)
      (g R : Fin C.l → Z → ℂ), C.IsInversionContinuation hc hb' φ (sourceLabels S) g R →
      ∀ (f : Y → ℂ), ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
      ∀ X : ℕ → DatumCentreSpace d, (datumSingletonChart d hb').IsOrderedPath X 0 (1 / 2) →
      ∀ (j : Fin b) (k : ↥((datumSingletonChart d hb').joinTargets (sourceLabels S) j))
        (v : Y → Y → ℂ), s j - s k.val = 1 →
        C.IsPathJump hc g (D := datumSingletonChart d hb') (sourceLabels S) X S f 0 (1 / 2) j k v →
        v ∈ evaluatedGramSpan s B) : P s := by
  have hb' : 0 < b := by omega
  obtain ⟨hS, hφ, f, hf, hs, w, hp⟩ := H
  obtain ⟨C, hc, c, _, he⟩ := exists_initialPairing F a d hd hS hφ
  obtain ⟨g, R, hg⟩ := (cuspidalPairGrowth F).inversion hb' hS hφ C hc
  obtain ⟨X, m, hX, _, hu, hinit⟩ := hg.initialPath hS hφ 0 (1 / 2) (by norm_num)
  obtain ⟨hint, hav⟩ := hinit f hf hs
  let V := projectedDatumPacket F a d hd hS hφ hf hs
  apply of_mem_evaluatedGramSpan (v := V) w hp _ hB
  have hpair : (fun y z => ⟪V y, V z⟫_ℂ) = (c : ℂ) • C.averagedPairing hc φ f (X (b - 1)) := by
    rw [← C.initialPairing_eq_averagedPairing hc hint]
    exact funext fun y => funext fun z => he _ hu hf hs y z
  rw [hpair, hav]
  apply Submodule.smul_mem
  apply Submodule.smul_mem
  have hG := hasDominantBounds_iff.mpr ⟨_, hg.1.complete⟩
  apply (Submodule.sub_mem_iff_left _ (intervalGramSpan_le_evaluated s B
    (hG.zero_mem hc hb' (by omega) hf hs))).mp
  obtain ⟨J, hJ, hsum⟩ := hG.path hc hb' hX le_rfl hf hs (show b - 1 < b by omega)
  rw [hsum]
  refine Submodule.sum_mem _ fun j _ => Submodule.sum_mem _ fun k _ => ?_
  by_cases hn : s (j.castLE (Nat.sub_le b 1)) - s k.val = 1
  · exact hj C hc hb' g R hg f hf hs X hX _ k _ hn (hJ j k)
  · exact ((hJ j k).separating hX hn).mem B

theorem HasDatumPacketEvaluation.resonance (H : HasDatumPacketEvaluation d hd S φ s)
    (hb : 1 < b) : HasDatumResonance (sourceLabels S) s := by
  by_contra hn
  apply H.of_resonant_jumps hb (B := False) (P := fun _ => False) (fun h => h.elim)
  intro C hc hb' g R hg f hf hs X hX j k v he _
  obtain ⟨hlt, heq⟩ := HeightIntervalChart.mem_joinTargets.mp k.property
  exact (hn ⟨j, k.val, hlt, heq, he⟩).elim

/-- The extreme jump already has an interval expansion. A failure of Speh
shape therefore requires a resonance involving an interior slot. -/
theorem HasDatumPacketEvaluation.interior_resonance (H : HasDatumPacketEvaluation d hd S φ s)
    (hb : 1 < b) (hn : ¬ HasResidualSpehShape F d (datumNormTwists F S s)) :
    ∃ j h, j < h ∧ sourceLabels S j = sourceLabels S h ∧ s j - s h = 1 ∧
      ¬ ((∀ i, j ≤ i) ∧ ∀ i, i ≤ h) := by
  by_contra h
  apply hn
  have hS := H.choose
  apply H.of_resonant_jumps hb (B := HasCommonDatumClass F S)
    (P := fun z => HasResidualSpehShape F d (datumNormTwists F S z)) (fun hB e => hB.speh F hb hS e)
  intro C hc hb' g R hg f hf hs X hX j k v he hv
  obtain ⟨hlt, heq⟩ := HeightIntervalChart.mem_joinTargets.mp k.property
  have hext := Classical.byContradiction fun hn' => h ⟨j, k.val, hlt, heq, he, hn'⟩
  exact intervalGramSpan_le_evaluated s _ (hv.mem_of_extremes hg.1.complete hX hext.1 hext.2 hf hs)

end Langlands.Global.GeneralLinearResidual
