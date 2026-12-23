import Langlands.Global.GeneralLinearResidualDatumSymmetry
import Langlands.Global.GeneralLinearResidualDatumSlotCancellation

/-! # The contribution returning to the given exponent -/
noncomputable section
open NumberField Set Filter
open scoped Classical Topology
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Langlands.Global.GeneralLinearResidual.DatumGramContour
variable {α : Type*} {b : ℕ} {L : Fin b → α} {s : Fin b → ℂ}
    {F : Type} [Field F] [NumberField F] {a : ℕ} {d : Fin b → ℕ}
    {hd : ∑ i, (d i + 1) = a + 1} (C : DatumGramContour F a d hd) (hc : C.HasCorootChart)
local notation "Y" => (Fin b → ℝ)
local notation "Z" => (Fin b → ℂ)
local notation "W" => Equiv.Perm (Fin b)

/-- Local sign change of the coefficients at each equality of labelled
coordinates through the exponent, away from the unit poles. -/
def HasEqualitySigns (g : Fin C.l → Z → ℂ) (L : Fin b → α) (s : Z) : Prop :=
  ∃ U : Set Z, IsOpen U ∧ s ∈ U ∧ ∀ p ∈ matchedEqualPairs L s, ∀ z ∈ U, z p.1 = z p.2 →
    coordinateDifferenceProduct (dominantPairs L) 1 z ≠ 0 → ∀ w ∈ C.weylSlots hc,
      g (C.indexOfSlot hc (w * Equiv.swap p.1 p.2)) z = -g (C.indexOfSlot hc w) z

/-- Weyl indices at which reflection followed by reordering fixes the exponent. -/
def matchingIndices (s : Z) : Finset (Fin C.l) :=
  Finset.univ.filter fun i => reflectedHeight s ∘ C.weylOrder hc i = s

/-- Sum of the matching coefficients with both Laplace factors and the
translation of the second argument inserted. -/
def matchingSum (s : Z) (f : Y → ℂ) (g : Fin C.l → Z → ℂ) (u : Y) (z : Z) : ℂ :=
  ∑ i ∈ C.matchingIndices hc s,
    C.laplaceWeight f i z * g i z * weylHeightTest (C.weylOrder hc i) 0 u z

private theorem matchingSum_slots (s : Z) (f : Y → ℂ) (g : Fin C.l → Z → ℂ) (u : Y) (z : Z) :
    C.matchingSum hc s f g u z = ∑ w ∈ (C.weylSlots hc).filter
      (fun w => reflectedHeight s ∘ (w⁻¹ : W) = s), C.slotTerm hc f g 0 u w z := by
  rw [matchingSum, matchingIndices, weylSlots, Finset.sum_filter, Finset.sum_filter, Finset.sum_map]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : (C.weylSlot hc i)⁻¹ = C.weylOrder hc i := inv_inv _
  rw [slotTerm, slotWeight, he, C.indexOfSlot_apply, mul_right_comm]

variable {C hc} {g G : Fin C.l → (Fin b → ℂ) → ℂ} {f : (Fin b → ℝ) → ℂ}

/-- The sign condition for the original coefficients forces the symmetrized
matching sum of the cleared coefficients to vanish to twice the equality
count. A common holomorphic multiplier is allowed before symmetrizing. -/
theorem HasEqualitySigns.local_bound (h : C.HasEqualitySigns hc g L s)
    (hr : ∀ i j, d i = d j) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f)
    {U : Set Z} (ho : IsOpen U) (hu : s ∈ U) (hG : ∀ i, DifferentiableOn ℂ (G i) U ∧
      ∀ z ∈ U, coordinateDifferenceProduct (dominantPairs L) 1 z ≠ 0 →
        G i z = coordinateDifferenceProduct (dominantPairs L) 1 z * g i z)
    {Q : Z → ℂ} (hQ : Differentiable ℂ Q) (u : Y) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ z in 𝓝 s,
      ‖datumOrbitSum L s (fun x => Q x * C.matchingSum hc s f G u x) z‖ ≤
        M * ‖z - s‖ ^ (2 * (matchedEqualPairs L s).card) := by
  obtain ⟨V,hV,hv,hneg⟩ := h
  let J := (C.weylSlots hc).filter fun w => reflectedHeight s ∘ (w⁻¹ : W) = s
  let H := C.matchingSum hc s f G u
  have hH : DifferentiableOn ℂ H U := by
    refine DifferentiableOn.fun_sum fun i _ => ?_
    exact (((C.differentiable_laplaceWeight hf hs i).differentiableOn).mul (hG i).1).mul
      (weylHeightTest_differentiable _ _ _).differentiableOn
  have he (z) (hz : z ∈ U ∩ V) (hn : coordinateDifferenceProduct (dominantPairs L) 1 z ≠ 0) :
      H z = coordinateDifferenceProduct (dominantPairs L) 1 z • ∑ w ∈ J, C.slotTerm hc f g 0 u w z := by
    rw [show (∑ w ∈ J, C.slotTerm hc f g 0 u w z) = _ from (C.matchingSum_slots hc s f g u z).symm,
      smul_eq_mul]
    unfold H matchingSum
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [(hG i).2 _ hz.1 hn]; ring
  refine datumOrbitSum_local_bound (ho.inter hV) ⟨hu,hv⟩
    (hQ.differentiableOn.mul (hH.mono inter_subset_left)) ?_
  intro p hp z hz hze
  obtain ⟨hlt,_,hse⟩ := mem_matchedEqualPairs.mp hp
  apply mul_eq_zero_of_right
  refine clearedPermutationSum_eq_zero_of_swap (dominantPairs L) J (C.slotTerm hc f g 0 u)
    (ho.inter hV) (hH.continuousOn.mono inter_subset_left) he hlt.ne ?_ ?_ hz hze
  · intro w hw
    obtain ⟨hw,heq⟩ := Finset.mem_filter.mp hw
    refine Finset.mem_filter.mpr ⟨C.swap_mem_weylSlots hc hw (hr _ _), ?_⟩
    have he' : reflectedHeight s ∘ Equiv.swap p.1 p.2 = reflectedHeight s :=
      funext (Equiv.apply_swap_eq_self (show reflectedHeight s p.1 = reflectedHeight s p.2 by
        simp [reflectedHeight, hse]))
    rw [mul_inv_rev, Equiv.swap_inv]
    exact (congrArg (fun t : Z => t ∘ (w⁻¹ : W)) he').trans heq
  · intro x hx hx' hn w hw
    have hw' := (Finset.mem_filter.mp hw).1
    rw [slotTerm, slotTerm, C.slotWeight_swap hc f 0 u hw' (hr _ _) hx',
      hneg p hp x hx.2 hx' hn w hw', mul_neg]

end Langlands.Global.GeneralLinearResidual.DatumGramContour
