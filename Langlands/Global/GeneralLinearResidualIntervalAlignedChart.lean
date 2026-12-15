import Langlands.Global.GeneralLinearResidualDatumRegroupedStrip
import Langlands.Global.GeneralLinearResidualIntervalRestriction

/-! # Simultaneous alignment of intervals in block coordinates -/
noncomputable section
open Set Submodule
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Langlands.Global.GeneralLinearResidual.HeightIntervalChart

variable {b : ℕ} (D : HeightIntervalChart b)
local notation "J" => Fin D.k
local notation "E" => IntervalCentreEuclideanSpace D.m D.d

/-- Original block labels belonging to one interval. -/
def slotFibre (j : J) : Finset (Fin b) := Finset.univ.filter fun i => (D.slots i).1 = j

@[simp] theorem mem_slotFibre {j : J} {i : Fin b} : i ∈ D.slotFibre j ↔ (D.slots i).1 = j := by
  simp [slotFibre]

/-- Retraction to the interval plane by fixing the first coordinate of each interval. -/
def restrictBlocks (s : Fin b → ℂ) (i : Fin b) : ℂ :=
  s (D.slots.symm ⟨(D.slots i).1, ⟨0, D.hm _⟩⟩) - ((D.slots i).2.val : ℂ)

theorem differentiable_restrictBlocks : Differentiable ℂ D.restrictBlocks := by
  apply differentiable_pi.mpr
  intro i
  unfold restrictBlocks
  fun_prop

@[simp] theorem slot_val_symm (p : Σ j, Fin (D.m j)) :
    (D.slots (D.slots.symm p)).2.val = p.2.val :=
  congrArg (fun y : Σ j, Fin (D.m j) => y.2.val) (D.slots.apply_symm_apply p)

@[simp] theorem restrictBlocks_lineParameter (x : D.Centre) (u w : E) (ζ : ℂ) :
    D.restrictBlocks (D.lineParameter x u w ζ) = D.lineParameter x u w ζ := by
  funext i
  simp [restrictBlocks, lineParameter, intervalArray, intervalExponent]
  ring

/-- The auxiliary direction gives distinct slopes to distinct intervals. -/
def blockDirection (i : Fin b) : ℂ := ((D.slots i).1.val : ℂ)

variable (t : Fin D.k → ℤ)

/-- The integer heights at the reference alignment, with first entries `t`. -/
def referenceHeight (i : Fin b) : ℤ := t (D.slots i).1 - (D.slots i).2.val

def referenceLower (j : J) : ℤ := t j - D.m j + 1

theorem referenceLower_le (j : J) : D.referenceLower t j ≤ t j := by
  unfold referenceLower
  have := D.hm j
  omega

theorem injOn_referenceHeight (j : J) : InjOn (D.referenceHeight t) (D.slotFibre j) := by
  intro i hi k hk he
  apply D.slots.injective
  have h := (D.mem_slotFibre.mp hi).trans (D.mem_slotFibre.mp hk).symm
  simp only [referenceHeight, h, sub_right_inj, Nat.cast_inj] at he
  exact Sigma.ext h ((Fin.heq_ext_iff (congrArg D.m h)).mpr he)

theorem image_referenceHeight (j : J) :
    (D.slotFibre j).image (D.referenceHeight t) = Finset.Icc (D.referenceLower t j) (t j) := by
  ext n
  rw [Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have ha := (D.slots i).2.isLt
    rw [← D.mem_slotFibre.mp hi]
    unfold referenceLower referenceHeight
    omega
  · intro hn
    unfold referenceLower at hn
    let i : Fin (D.m j) := ⟨(t j - n).toNat, by omega⟩
    refine ⟨D.slots.symm ⟨j, i⟩, by simp, ?_⟩
    simp only [referenceHeight, Equiv.apply_symm_apply, D.slot_val_symm, i]
    omega

/-- Translation of an interval away from the reference alignment. -/
def intervalShift (s : Fin b → ℂ) (j : J) : ℂ :=
  s (D.slots.symm ⟨j, ⟨0, D.hm j⟩⟩) - t j

theorem restrictBlocks_eq (s : Fin b → ℂ) (i : Fin b) :
    D.restrictBlocks s i = (D.referenceHeight t i : ℂ) + D.intervalShift t s (D.slots i).1 := by
  simp [restrictBlocks, referenceHeight, intervalShift]

def pairFibre (n : ℤ) (p : J × J) : Finset (Fin b × Fin b) :=
  intervalCoordinatePairs (D.slotFibre p.1) (D.slotFibre p.2) (D.referenceHeight t) n

theorem mem_pairFibre {n : ℤ} {p : J × J} {q : Fin b × Fin b} :
    q ∈ D.pairFibre t n p ↔ ((D.slots q.1).1, (D.slots q.2).1) = p ∧
      D.referenceHeight t q.1 - D.referenceHeight t q.2 = n := by
  simp [pairFibre, intervalCoordinatePairs, Prod.ext_iff]

/-- Union over the selected ordered pairs of intervals. -/
def alignedPairs (P : Finset (J × J)) (n : ℤ) : Finset (Fin b × Fin b) :=
  P.biUnion (D.pairFibre t n)

theorem alignedPairs_transverse (P : Finset (J × J)) (hP : ∀ p ∈ P, p.1 ≠ p.2) (n : ℤ) :
    HasTransverseCoordinateLine (D.alignedPairs t P n) D.restrictBlocks D.blockDirection := by
  refine ⟨fun q => D.blockDirection q.1 - D.blockDirection q.2, ?_, ?_⟩
  · intro q hq
    obtain ⟨p, hp, hq⟩ := Finset.mem_biUnion.mp hq
    have he := (D.mem_pairFibre t).mp hq
    have hne := hP p hp
    rw [← he.1] at hne
    exact sub_ne_zero.mpr fun h => hne (Fin.ext (Nat.cast_injective (R := ℂ) h))
  · intro s z q _
    simp [restrictBlocks, blockDirection]
    ring

theorem alignedPairs_oriented (P : Finset (J × J)) (hP : ∀ p ∈ P, p.swap ∉ P) (n : ℤ) :
    ∀ q ∈ D.alignedPairs t P n, q.swap ∉ D.alignedPairs t P n := by
  intro q hq hq'
  obtain ⟨p, hp, hq⟩ := Finset.mem_biUnion.mp hq
  obtain ⟨r, hr, hq'⟩ := Finset.mem_biUnion.mp hq'
  apply hP p hp
  rw [← ((D.mem_pairFibre t).mp hq).1, show ((D.slots q.1).1, (D.slots q.2).1).swap = r from
    ((D.mem_pairFibre t).mp hq').1]
  exact hr

theorem product_alignedPairs (P : Finset (J × J)) (s : Fin b → ℂ) (n : ℤ) :
    coordinateDifferenceProduct (D.alignedPairs t P n) n (D.restrictBlocks s) =
      ∏ p ∈ P, (D.intervalShift t s p.1 - D.intervalShift t s p.2) ^ (D.pairFibre t n p).card := by
  unfold coordinateDifferenceProduct alignedPairs
  rw [Finset.prod_biUnion]
  · refine Finset.prod_congr rfl fun p _ => ?_
    rw [← Finset.prod_const]
    refine Finset.prod_congr rfl fun q hq => ?_
    obtain ⟨he, hd⟩ := (D.mem_pairFibre t).mp hq
    rw [D.restrictBlocks_eq t s q.1, D.restrictBlocks_eq t s q.2, ← he, ← hd, Int.cast_sub]
    ring
  · intro p _ q _ hpq
    refine Finset.disjoint_left.mpr fun r hr hr' => hpq ?_
    exact ((D.mem_pairFibre t).mp hr).1.symm.trans ((D.mem_pairFibre t).mp hr').1

/-- The possible pole order after equality factors cancel. -/
def alignedPoleOrder (p : J × J) := (D.pairFibre t 1 p).card - (D.pairFibre t 0 p).card

theorem alignedPoleOrder_eq (p : J × J) :
    D.alignedPoleOrder t p = if D.referenceLower t p.2 < D.referenceLower t p.1 ∧
      D.referenceLower t p.1 ≤ t p.2 + 1 ∧ t p.2 + 1 ≤ t p.1 then 1 else 0 :=
  intervalPairClearingPower_eq (D.injOn_referenceHeight t p.1) (D.injOn_referenceHeight t p.2)
    (D.referenceLower_le t p.2) (D.image_referenceHeight t p.1) (D.image_referenceHeight t p.2)

/-- Residual clearing product on the interval plane. -/
def alignedPoleProduct (P : Finset (J × J)) (s : Fin b → ℂ) : ℂ :=
  ∏ p ∈ P, (D.intervalShift t s p.1 - D.intervalShift t s p.2) ^ D.alignedPoleOrder t p

/-- Excess zero factors of the restricted quotient. -/
def alignedZeroProduct (P : Finset (J × J)) (s : Fin b → ℂ) : ℂ :=
  ∏ p ∈ P, (D.intervalShift t s p.1 - D.intervalShift t s p.2) ^
    ((D.pairFibre t 0 p).card - (D.pairFibre t 1 p).card)

theorem differentiable_alignedZeroProduct (P : Finset (J × J)) :
    Differentiable ℂ (D.alignedZeroProduct t P) := by
  unfold alignedZeroProduct intervalShift
  fun_prop

theorem aligned_product_identity (P : Finset (J × J)) (s : Fin b → ℂ) :
    coordinateDifferenceProduct (D.alignedPairs t P 0) 0 (D.restrictBlocks s) * D.alignedPoleProduct t P s =
      coordinateDifferenceProduct (D.alignedPairs t P 1) 1 (D.restrictBlocks s) * D.alignedZeroProduct t P s := by
  have h₀ := D.product_alignedPairs t P s 0
  have h₁ := D.product_alignedPairs t P s 1
  rw [Int.cast_zero] at h₀
  rw [Int.cast_one] at h₁
  rw [h₀, h₁, alignedPoleProduct, alignedZeroProduct, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [← pow_add, ← pow_add, alignedPoleOrder]
  congr 1
  omega

end Langlands.Global.GeneralLinearResidual.HeightIntervalChart
