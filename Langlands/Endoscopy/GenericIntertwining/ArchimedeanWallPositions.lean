import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallFolding

/-! # Densities of the real character positions of Weil blocks -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall

open ArchimedeanFactors Langlands.LocalFactor.Archimedean RealSwapGamma Filter
open scoped _root_.Topology

/-- A sign and a radial exponent for each diagonal position in a real block. -/
inductive RealPositions : RealBlock → List (Fin 2 × ℂ) → Prop where
  | character (c : RealCharacterData) : RealPositions (.character c) [(c.parity, c.exponent)]
  | induced (c : ComplexCharacterData) (p q : Fin 2) (h : (c.weight.natAbs + p.val + q.val) % 2 = 1) :
    RealPositions (.induced c) [(p, c.exponent + (c.weight.natAbs : ℂ) / 2),
      (q, c.exponent - (c.weight.natAbs : ℂ) / 2)]

/-- The two signs add and the exponents add in a tensor product. -/
def positionPairs (xs ys : List (Fin 2 × ℂ)) : List (Fin 2 × ℂ) :=
  xs.flatMap fun x => ys.map fun y => (x.1 + y.1, x.2 + y.2)

def positionDensity (xs : List (Fin 2 × ℂ)) (z : ℂ) : ℂ :=
  (xs.map fun x => realPair x.1 (z + x.2)).prod

def blockDensity (bs : List RealBlock) (z : ℂ) : ℂ :=
  (bs.map fun b => realBlockDensity b z).prod

namespace RealPositions

variable {b c : RealBlock} {xs ys : List (Fin 2 × ℂ)}

theorem length (h : RealPositions b xs) : xs.length = b.rank := by cases h <;> rfl

private theorem shifted (c : ComplexCharacterData) (p q : Fin 2)
    (h : (c.weight.natAbs + p.val + q.val) % 2 = 1) (s t : ℂ) :
    ∀ᶠ z in 𝓝[≠] t, realPair p (z + s + (c.weight.natAbs : ℂ) / 2) *
      realPair q (z + s - (c.weight.natAbs : ℂ) / 2) = inducedPair c.weight.natAbs (z + s) := by
  have hs := (shift_punctured 1 s one_ne_zero t).eventually (splitDensity_eq _ p q h _)
  simpa only [one_mul, splitDensity, EventuallyEq] using hs

theorem density (h : RealPositions b xs) (t : ℂ) :
    positionDensity xs =ᶠ[𝓝[≠] t] realBlockDensity b := by
  cases h with
  | character c => simp [positionDensity, realBlockDensity, EventuallyEq]
  | induced c p q hp =>
    filter_upwards [shifted c p q hp c.exponent t] with z hz
    simpa [positionDensity, realBlockDensity, add_assoc, sub_eq_add_neg] using hz

private theorem weights (m n : ℤ) (z : ℂ) :
    inducedPair (m.natAbs + n.natAbs) z * inducedPair ((m.natAbs : ℤ) - n.natAbs).natAbs z =
    inducedPair (m + n).natAbs z * inducedPair (m + -n).natAbs z := by
  have h : (m.natAbs + n.natAbs = (m + n).natAbs ∧
      ((m.natAbs : ℤ) - n.natAbs).natAbs = (m + -n).natAbs) ∨
    (m.natAbs + n.natAbs = (m + -n).natAbs ∧
      ((m.natAbs : ℤ) - n.natAbs).natAbs = (m + n).natAbs) := by omega
  rcases h with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> rw [ha,hb]
  exact mul_comm _ _

set_option maxHeartbeats 800000 in
theorem tensor (hx : RealPositions b xs) (hy : RealPositions c ys) (t : ℂ) :
    positionDensity (positionPairs xs ys) =ᶠ[𝓝[≠] t] blockDensity (b.tensor c) := by
  cases hx with
  | character d =>
    cases hy with
    | character e =>
      filter_upwards with z
      simp [positionDensity, positionPairs, blockDensity, RealBlock.tensor, realBlockDensity,
        RealCharacterData.mul]
    | induced e p q hp =>
      have he : (e.weight.natAbs + (d.parity+p).val + (d.parity+q).val) % 2 = 1 := by
        simp only [Fin.val_add]; omega
      filter_upwards [shifted e _ _ he (e.exponent + d.exponent) t] with z hz
      simpa [positionDensity, positionPairs, blockDensity, RealBlock.tensor, realBlockDensity,
        ComplexCharacterData.twistReal, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hz
  | induced d p q hp =>
    cases hy with
    | character e =>
      have he : (d.weight.natAbs + (p+e.parity).val + (q+e.parity).val) % 2 = 1 := by
        simp only [Fin.val_add]; omega
      filter_upwards [shifted d _ _ he (d.exponent + e.exponent) t] with z hz
      simpa [positionDensity, positionPairs, blockDensity, RealBlock.tensor, realBlockDensity,
        ComplexCharacterData.twistReal, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hz
    | induced e r s _ =>
      have hs := (shift_punctured 1 (d.exponent + e.exponent) one_ne_zero t).eventually
        (tensorDensity_eq d.weight.natAbs e.weight.natAbs p q r s hp _)
      filter_upwards [hs] with z hz
      rw [one_mul, weights d.weight e.weight] at hz
      simpa [positionDensity, positionPairs, blockDensity, RealBlock.tensor, realBlockDensity,
        ComplexCharacterData.mul, ComplexCharacterData.conj, tensorDensity, splitDensity,
        sub_eq_add_neg, add_assoc, add_comm, add_left_comm, mul_assoc, mul_comm, mul_left_comm] using hz

end RealPositions

/-- Resolve an ordered Weil presentation into its consecutive character positions. -/
inductive RealPositionList : List RealBlock → List (Fin 2 × ℂ) → Prop where
  | nil : RealPositionList [] []
  | cons {b bs xs ys} (h : RealPositions b xs) (hs : RealPositionList bs ys) :
    RealPositionList (b :: bs) (xs ++ ys)

namespace RealPositionList

variable {b : RealBlock} {bs cs : List RealBlock} {xs ys : List (Fin 2 × ℂ)}

theorem length (h : RealPositionList bs xs) : xs.length = realRank bs := by
  induction h with
  | nil => rfl
  | cons h _ ih => rw [List.length_append, h.length, ih, realRank_cons]

theorem density (h : RealPositionList bs xs) (t : ℂ) :
    positionDensity xs =ᶠ[𝓝[≠] t] blockDensity bs := by
  induction h with
  | nil => exact EventuallyEq.rfl
  | cons h _ ih =>
    filter_upwards [h.density t, ih] with z hz he
    simpa only [positionDensity, blockDensity, List.map_append, List.prod_append,
      List.map_cons, List.prod_cons] using congrArg₂ (· * ·) hz he

private theorem right_append (xs ys zs : List (Fin 2 × ℂ)) (z : ℂ) :
    positionDensity (positionPairs xs (ys ++ zs)) z =
    positionDensity (positionPairs xs ys) z * positionDensity (positionPairs xs zs) z := by
  induction xs with
  | nil => simp [positionDensity, positionPairs]
  | cons x xs ih =>
    simp only [positionPairs, List.flatMap_cons, List.map_append, positionDensity,
      List.prod_append] at ih ⊢
    rw [ih, mul_mul_mul_comm]

private theorem row (hx : RealPositions b xs) (hy : RealPositionList cs ys) (t : ℂ) :
    positionDensity (positionPairs xs ys) =ᶠ[𝓝[≠] t] blockDensity (cs.flatMap b.tensor) := by
  induction hy with
  | nil => cases hx <;> simp [positionDensity, positionPairs, blockDensity, EventuallyEq]
  | cons h _ ih =>
    filter_upwards [hx.tensor h t, ih] with z hz he
    rw [right_append, hz, he]
    simp only [blockDensity, List.flatMap_cons, List.map_append, List.prod_append]

theorem tensor (hx : RealPositionList bs xs) (hy : RealPositionList cs ys) (t : ℂ) :
    positionDensity (positionPairs xs ys) =ᶠ[𝓝[≠] t] blockDensity (realPairBlocks bs cs) := by
  induction hx with
  | nil => exact EventuallyEq.rfl
  | cons h _ ih =>
    filter_upwards [row h hy t, ih] with z hz he
    simpa only [positionDensity, positionPairs, realPairBlocks, blockDensity,
      List.flatMap_append, List.flatMap_cons, List.map_append, List.prod_append] using
      congrArg₂ (· * ·) hz he

/-- The contribution of a list of real positions with additive character scale `a`. -/
def scaled (a : ℝˣ) (xs : List (Fin 2 × ℂ)) (z : ℂ) : ℂ :=
  ((|(a : ℝ)| : ℝ) : ℂ)⁻¹ ^ xs.length * positionDensity xs z

theorem scaled_density {X : RealBlocks} (h : RealPositionList X.blocks xs) (a : ℝˣ) (t : ℂ) :
    scaled a xs =ᶠ[𝓝[≠] t] X.density a := by
  filter_upwards [h.density t] with z hz
  rw [scaled, h.length, hz]
  rfl

private theorem length_pairs (xs ys : List (Fin 2 × ℂ)) :
    (positionPairs xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [positionPairs]
  | cons _ _ ih =>
    rw [positionPairs, List.flatMap_cons, List.length_append, List.length_map,
      ← positionPairs, ih, List.length_cons, Nat.add_mul, one_mul, add_comm]

theorem scaled_tensor {X Y : RealBlocks} (hx : RealPositionList X.blocks xs)
    (hy : RealPositionList Y.blocks ys) (a : ℝˣ) (t : ℂ) :
    scaled a (positionPairs xs ys) =ᶠ[𝓝[≠] t] (X.pair Y).density a := by
  filter_upwards [hx.tensor hy t] with z hz
  rw [scaled, length_pairs, hx.length, hy.length, ← realRank_realPairBlocks, hz]
  rfl

end RealPositionList
end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall
