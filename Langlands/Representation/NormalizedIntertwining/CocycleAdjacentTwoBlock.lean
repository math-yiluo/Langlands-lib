import Langlands.Representation.NormalizedIntertwining.CocycleAdjacentCoordinates
import Langlands.Representation.NormalizedIntertwining.CocycleAdjacentScalar
import Langlands.Representation.Shahidi.Induction
import Langlands.Representation.Shahidi.IntertwiningIntegral

/-! # The adjacent integral on two blocks -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis MeasureTheory RankinSelberg

universe uF uV

variable {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}

private theorem permutedTwoBlocks_index_first (a : Fin n) :
    (permutedShape (Shahidi.twoBlocks m n hm hn) (Equiv.swap 0 1)).index (0 : Fin 2) a =
      Fin.cast (Nat.add_comm n m) (a.castAdd m) := by
  change (Shahidi.swappedTwoBlocks m n hm hn).index 0 a = _
  rw [Shahidi.swappedTwoBlocks_index hm hn 0 a, Shahidi.twoBlocks_index_first]

private theorem permutedTwoBlocks_index_second (a : Fin m) :
    (permutedShape (Shahidi.twoBlocks m n hm hn) (Equiv.swap 0 1)).index (1 : Fin 2) a =
      Fin.cast (Nat.add_comm n m) (a.natAdd n) := by
  change (Shahidi.swappedTwoBlocks m n hm hn).index 1 a = _
  rw [Shahidi.swappedTwoBlocks_index hm hn 1 a, Shahidi.twoBlocks_index_second]

/-- In the two-block integral the inverse unsigned lift is Shahidi's `w_(m,n)`. -/
theorem permutation_twoBlocks_swap_inv {R : Type uF} [CommRing R] :
    (permutation (m + n) R (coordinatePerm (Shahidi.twoBlocks m n hm hn)
      (Equiv.swap 0 1)))⁻¹ = Shahidi.blockWeyl m n R := by
  let B := Shahidi.twoBlocks m n hm hn
  let t : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  rw [permutation_inv, Shahidi.blockWeyl]
  apply congrArg (permutation (m + n) R)
  apply Equiv.ext
  intro a
  obtain ⟨a, rfl⟩ := (finCongr (Nat.add_comm n m)).surjective a
  induction a using Fin.addCases
  · rename_i x
    change (B.blockPermutation t⁻¹).symm (Fin.cast (Nat.add_comm n m) (x.castAdd m)) =
      Shahidi.blockWeylPermutation m n (Fin.cast (Nat.add_comm n m) (x.castAdd m))
    rw [Shahidi.blockWeylPermutation_first, ← permutedTwoBlocks_index_first hm hn x]
    exact (B.blockPermutation_symm_index t⁻¹ (0 : Fin 2) x).trans
      (Shahidi.twoBlocks_index_second hm hn x)
  · rename_i x
    change (B.blockPermutation t⁻¹).symm (Fin.cast (Nat.add_comm n m) (x.natAdd n)) =
      Shahidi.blockWeylPermutation m n (Fin.cast (Nat.add_comm n m) (x.natAdd n))
    rw [Shahidi.blockWeylPermutation_second, ← permutedTwoBlocks_index_second hm hn x]
    exact (B.blockPermutation_symm_index t⁻¹ (1 : Fin 2) x).trans
      (Shahidi.twoBlocks_index_first hm hn x)

/-- The two-block inversion radical has the rectangular matrix entries of `U'`. -/
theorem adjacentRectangleRadical_twoBlocks (Y : Matrix (Fin n) (Fin m) F.Carrier) :
    adjacentRectangleRadical (Shahidi.twoBlocks m n hm hn) (i := (0 : Fin 2))
      (j := (1 : Fin 2)) (by rfl) Y = Shahidi.intertwiningUnipotent m n F.Carrier Y := by
  let B := Shahidi.twoBlocks m n hm hn
  let C := permutedShape B (Equiv.swap 0 1)
  let h : (0 : Fin 2).val + 1 = (1 : Fin 2).val := rfl
  apply Matrix.GeneralLinearGroup.ext
  intro a b
  obtain ⟨a, rfl⟩ := (finCongr (Nat.add_comm n m)).surjective a
  obtain ⟨b, rfl⟩ := (finCongr (Nat.add_comm n m)).surjective b
  change adjacentRectangleRadical B h Y (Fin.cast (Nat.add_comm n m) a)
    (Fin.cast (Nat.add_comm n m) b) = Shahidi.upper n m F.Carrier Y a b
  induction a using Fin.addCases <;> induction b using Fin.addCases
  · rename_i x y
    rw [← permutedTwoBlocks_index_first hm hn x, ← permutedTwoBlocks_index_first hm hn y,
      Shahidi.upper_first_first]
    exact C.radicalMatrix_apply_same F.Carrier _ (0 : Fin 2) x y
  · rename_i x y
    rw [← permutedTwoBlocks_index_first hm hn x, ← permutedTwoBlocks_index_second hm hn y,
      Shahidi.upper_first_second]
    exact adjacentRectangleRadical_apply B h Y x y
  · rename_i x y
    rw [← permutedTwoBlocks_index_second hm hn x, ← permutedTwoBlocks_index_first hm hn y,
      Shahidi.upper_second_first]
    exact C.radicalMatrix_apply_lower F.Carrier _ (by decide : (0 : Fin 2) < 1) x y
  · rename_i x y
    rw [← permutedTwoBlocks_index_second hm hn x, ← permutedTwoBlocks_index_second hm hn y,
      Shahidi.upper_second_second]
    exact C.radicalMatrix_apply_same F.Carrier _ (1 : Fin 2) x y

set_option maxHeartbeats 850000 in
/-- On two blocks, Shahidi's unsigned integrand has weak integral equal to
the signed value divided by the central character contribution of the lift. -/
theorem intertwiningIntegral_twoBlocks {T : F.TopologicalData}
    (ν : letI := T.topology; letI := borel F.Carrier; AdditiveHaarMeasure F.Carrier)
    (hν : letI := T.topology; letI := borel F.Carrier; SigmaFinite ν.measure)
    (π : Blocks.{uF, uV} T (Shahidi.twoBlocks m n hm hn))
    {ω : Fin 2 → (F.Carrierˣ →* ℂˣ)}
    (hω : letI := T.topology
      ∀ k, Classification.HasScalarCharacter (π k).representation GeneralLinear.scalar (ω k))
    (s : Fin 2 → ℂ) :
    letI := T.topology
    letI := borel F.Carrier
    let B := Shahidi.twoBlocks m n hm hn
    let t : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    ∀ {A : InducedMap T B π s (permutedBlocks (T := T) (B := B) t π)
        (permutedParameter (B := B) t s)},
      IsIntertwiningIntegral (T := T) (B := B) ν.measure t π s A →
      ∀ (f : induced T B π s) (g : GeneralLinear (m + n) F.Carrier),
        SmoothWeakIntegral.HasIntegral (embeddedInducing T B π s).representation
          (rectangularMeasure ν n m)
          (Shahidi.intertwiningIntegrand m n g (inducedEval (T := T) (B := B) (π := π) (s := s) f))
          (((ω 0 (-1) : ℂ) ^ n)⁻¹ • (tensorReindex (T := T) (B := B) π t).symm
            (inducedEval (T := T) (B := permutedShape B t) (π := permutedBlocks t π)
              (s := permutedParameter t s) (A f) g)) := by
  let := T.topology
  let : MeasurableSpace F.Carrier := borel F.Carrier
  intro B t A hA f g
  let c : ℂ := (ω 0 (-1) : ℂ) ^ n
  let ev := Shahidi.intertwiningIntegrand m n g (inducedEval (T := T) (B := B) (π := π) (s := s) f)
  let h : (0 : Fin 2).val + 1 = (1 : Fin 2).val := rfl
  let signed (Y : Matrix (Fin n) (Fin m) F.Carrier) :=
    inducedEval (T := T) (B := B) (π := π) (s := s) f ((weylRepresentative B t)⁻¹ *
      adjacentRectangleRadical B h Y * g)
  let v := (tensorReindex (T := T) (B := B) π t).symm
    (inducedEval (T := T) (B := permutedShape B t) (π := permutedBlocks t π)
      (s := permutedParameter t s) (A f) g)
  have harg : signed = c • ev := by
    funext Y
    change inducedEval (T := T) (B := B) (π := π) (s := s) f
      ((weylRepresentative B t)⁻¹ * adjacentRectangleRadical B h Y * g) = c • ev Y
    rw [mul_assoc]
    have hsign := inducedEval_adjacentLift_inv_mul T (Shahidi.twoBlocks m n hm hn)
      (i := (0 : Fin 2)) (j := (1 : Fin 2)) h π hω s f
      (adjacentRectangleRadical (Shahidi.twoBlocks m n hm hn) h Y * g)
    rw [prod_adjacentLiftSigns, permutation_twoBlocks_swap_inv hm hn] at hsign
    refine hsign.trans (congrArg (fun x => c • inducedEval (T := T) (B := B) (π := π) (s := s)
      f x) ?_)
    exact (mul_assoc _ _ _).symm.trans (congrArg (fun u => Shahidi.blockWeyl m n F.Carrier * u * g)
      (adjacentRectangleRadical_twoBlocks hm hn Y))
  have hi : SmoothWeakIntegral.HasIntegral (embeddedInducing T B π s).representation
      (rectangularMeasure ν n m) signed v :=
    intertwiningIntegral_adjacentRectangle (T := T) (Shahidi.twoBlocks m n hm hn) ν hν
      (i := (0 : Fin 2)) (j := (1 : Fin 2)) h π s (A := A) hA f g
  rw [harg] at hi
  have hc : c ≠ 0 := pow_ne_zero _ (Units.ne_zero _)
  have hcancel : c⁻¹ • (c • ev) = ev := by
    funext Y
    simp only [Pi.smul_apply, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have hscaled := hi.smul c⁻¹
  erw [hcancel] at hscaled
  exact hscaled

end Langlands.NormalizedIntertwining
