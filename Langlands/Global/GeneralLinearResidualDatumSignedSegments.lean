import Langlands.Global.GeneralLinearResidualDatumMatchingSum
import Langlands.Global.GeneralLinearResidualDatumOrbitGram

/-! # Cancellation on the planes approaching an ordered exponent -/
noncomputable section
open NumberField Set Filter
open scoped Classical Topology
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Langlands.Global.GeneralLinearResidual.DatumGramContour
variable {α : Type*} {b : ℕ} {L : Fin b → α} {s : Fin b → ℂ}
    {F : Type} [Field F] [NumberField F] {a : ℕ} {d : Fin b → ℕ}
    {hd : ∑ i, (d i + 1) = a + 1} (C : DatumGramContour F a d hd) (hc : C.HasCorootChart)
local notation "Y" => (Fin b → ℝ)
local notation "Z" => (Fin b → ℂ)
local notation "P" => (Fin b × Fin b)

/-- Regularity on the moving segments and the gain in the matching sum
from two zeros per equality of labelled coordinates at the exponent. -/
def HasSignedSegments (f : Y → ℂ) (G : Fin C.l → Z → ℂ) (L : Fin b → α) (s : Z)
    {D : HeightIntervalChart b} (x : ℝ → D.Centre) (y : D.Centre) (N : ℕ) : Prop :=
  C.HasScaledSegments G x y (matchedUnitPairs L s).card N ∧
    ∀ u, D.HasLocalPlaneBound x (fun T v => datumOrbitSum L s
      (C.matchingSum hc s f G u) (D.planeParameter (x T) v)) s
        (matchedUnitPairs L s).card (2 * (matchedEqualPairs L s).card)

variable {C hc} {g G : Fin C.l → (Fin b → ℂ) → ℂ} {f : (Fin b → ℝ) → ℂ}
    {D : HeightIntervalChart b} {x : ℝ → D.Centre} {y : D.Centre}

private theorem orbit_div (hr : Antitone fun i => (s i).re) {Q : Z → ℂ}
    (he : ∀ i z, G i z = Q z * (g i z / coordinateDifferenceProduct (matchedUnitPairs L s) 1 z))
    (u : Y) (z : Z) :
    datumOrbitSum L s (C.matchingSum hc s f G u) z =
      datumOrbitSum L s (fun w => Q w * C.matchingSum hc s f g u w) z /
        coordinateDifferenceProduct (matchedUnitPairs L s) 1 z := by
  unfold datumOrbitSum
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun e _ => ?_
  dsimp only [matchingSum]
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [he, matchedUnitProduct_comp hr]
  ring

theorem HasDominantBounds.signed_segments (H : C.HasDominantBounds g L)
    (h : C.HasEqualitySigns hc g L s) (hr : ∀ i j, d i = d j)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f)
    (ho : Antitone (fun i => (s i).re))
    (hx : ∀ T : ℝ, 1 ≤ T → ∀ i, D.realSlots (x T) i = (1 + T⁻¹) * (s i).re)
    (hy : Antitone (D.realSlots y)) (hyl : ∀ p ∈ dominantPairs L, 2 ≤ D.realSlots y p.1 - D.realSlots y p.2)
    {J : Finset P} (hJ : J ⊆ dominantPairs L) (hj : dominantPairs L \ J = matchedUnitPairs L s)
    (t : P → ℝ) : ∃ G N, C.HasSignedSegments hc f G L s x y N ∧
      ∀ i v, G i (D.planeParameter y v) =
        wallMultiplier J t (D.planeParameter y v) * g i (D.planeParameter y v) := by
  obtain ⟨G,N,U,F₀,Q,hG,he,hU,hu,hdF,hdQ,hform,hden⟩ := H.scaled_segments_factored ho hx hy hyl hJ
    (by rw [hj]; exact fun _ hp => (mem_matchedUnitPairs.mp hp).2.2) t
  rw [hj] at hG hform hden
  refine ⟨G,N,⟨hG,fun u => ?_⟩,he⟩
  obtain ⟨M,hm,hM⟩ := h.local_bound hr hf hs hU hu hdF hdQ u
  refine ⟨M,hm,?_⟩
  filter_upwards [hM] with z hz
  rintro T ht v rfl
  rw [orbit_div ho hform, norm_div]
  have ht' : 0 < T := one_pos.trans_le ht
  refine (div_le_div₀ (by positivity) hz (by positivity) (hden T ht v)).trans ?_
  rw [inv_pow, div_inv_eq_mul, mul_right_comm]

end Langlands.Global.GeneralLinearResidual.DatumGramContour
