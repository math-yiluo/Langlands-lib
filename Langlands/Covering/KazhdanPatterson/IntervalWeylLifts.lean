import Langlands.Covering.KazhdanPatterson.CoordinateUnipotentLifts
import Langlands.Covering.KazhdanPatterson.IntervalPermutations
import Langlands.Covering.KazhdanPatterson.WeylBraid

/-! # Reduced Weyl words transported along an interval -/

namespace Langlands.KazhdanPatterson

open Matrix (SpecialLinearGroup)
open GeneralLinear (permutationInversionCount)

variable {r s : ℕ} (a : ℕ) (ha : a + (r + 1) ≤ s + 1)

/-- The simple positions corresponding to an interval inclusion of coordinates. -/
def intervalSimpleIndex : Fin r ↪ Fin s := intervalCoordinateEmbedding a (by omega)

@[simp]
theorem intervalSimpleIndex_castSucc (i : Fin r) :
    (intervalSimpleIndex a ha i).castSucc = intervalCoordinateEmbedding a ha i.castSucc := rfl

@[simp]
theorem intervalSimpleIndex_succ (i : Fin r) :
    (intervalSimpleIndex a ha i).succ = intervalCoordinateEmbedding a ha i.succ := rfl

@[simp]
theorem intervalPermutation_simpleSwap (i : Fin r) :
    coordinatePermutationEmbedding (intervalCoordinateEmbedding a ha) (simpleSwap i) =
      simpleSwap (intervalSimpleIndex a ha i) := by
  rw [simpleSwap, coordinatePermutationEmbedding_swap, simpleSwap,
    intervalSimpleIndex_castSucc, intervalSimpleIndex_succ]

/-- The chosen reduced word, with all its simple positions on the indicated interval. -/
noncomputable def intervalWeylWord (w : Equiv.Perm (Fin (r + 1))) : List (Fin s) :=
  (weylReducedWord w).map (intervalSimpleIndex a ha)

@[simp]
theorem intervalWeylWord_prod (w : Equiv.Perm (Fin (r + 1))) :
    ((intervalWeylWord a ha w).map simpleSwap).prod =
      coordinatePermutationEmbedding (intervalCoordinateEmbedding a ha) w := by
  let j := coordinatePermutationEmbedding (intervalCoordinateEmbedding a ha)
  let l := weylReducedWord w
  rw [intervalWeylWord, List.map_map]
  change (l.map (fun i => simpleSwap (intervalSimpleIndex a ha i))).prod = j w
  simp_rw [← intervalPermutation_simpleSwap a ha]
  calc
    _ = j ((l.map simpleSwap).prod) := by simp only [map_list_prod, List.map_map, Function.comp_def, j]
    _ = j w := congrArg j (weylReducedWord_prod w)

@[simp]
theorem intervalWeylWord_length (w : Equiv.Perm (Fin (r + 1))) :
    (intervalWeylWord a ha w).length =
      permutationInversionCount (s + 1) (coordinatePermutationEmbedding (intervalCoordinateEmbedding a ha) w) := by
  rw [intervalWeylWord, List.length_map, weylReducedWord_length_eq_inversionCount,
    intervalPermutation_inversionCount]

variable {F : Type*} [Field F]

/-- The signed Weyl matrix in the large group is the interval word of simple matrices. -/
theorem intervalWeylMatrix_eq_word (w : Equiv.Perm (Fin (r + 1))) :
    weylMatrix (F := F) (coordinatePermutationEmbedding (intervalCoordinateEmbedding a ha) w) =
      ((intervalWeylWord a ha w).map simpleWeylMatrix).prod := by
  symm
  apply simpleWeylWord_eq_weylMatrix (intervalWeylWord_prod a ha w)
  rw [intervalWeylWord_length, weylReducedWord_length_eq_inversionCount]

/-- The canonical signed Weyl matrices commute with coordinate insertion on an interval. -/
theorem slCoordinateEmbedding_interval_weylMatrix (w : Equiv.Perm (Fin (r + 1))) :
    slCoordinateEmbedding (intervalCoordinateEmbedding a ha) (weylMatrix (F := F) w) =
      weylMatrix (coordinatePermutationEmbedding (intervalCoordinateEmbedding a ha) w) := by
  rw [intervalWeylMatrix_eq_word a ha, weylMatrix, map_list_prod, intervalWeylWord,
    List.map_map, List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_def, simpleWeylMatrix, rootWeylMatrix, map_mul, slCoordinateEmbedding_transvection,
    intervalSimpleIndex_castSucc, intervalSimpleIndex_succ]

section Lift

variable {t : ℕ} (b : ℕ) (hb : b + (r + 1) ≤ t + 1) {W V : Type*} [Group W] [Group V]
  {p : W →* SpecialLinearGroup (Fin (s + 1)) F} {q : V →* SpecialLinearGroup (Fin (t + 1)) F}
  (f : Fin (s + 1) ↪ Fin (t + 1))
  (hf : ∀ i : Fin (r + 1), f (intervalCoordinateEmbedding a ha i) = intervalCoordinateEmbedding b hb i)
  (lift : W →* V) (hlift : q.comp lift = (slCoordinateEmbedding f).comp p)
  (e : ℕ) (he : (e : F) ≠ 0) (hp : Function.Surjective p) (hq : Function.Surjective q)
  (hcp : p.ker ≤ Subgroup.center W) (hkp : ∀ z ∈ p.ker, z ^ e = 1)
  (hcq : q.ker ≤ Subgroup.center V) (hkq : ∀ z ∈ q.ker, z ^ e = 1)

include hf hlift hcp hkp hcq hkq in
/-- A map of central covers carries the normalized Weyl lift on one interval to the lift
on its included interval. The coordinate injection may have gaps outside that interval. -/
theorem map_intervalWeylLift (w : Equiv.Perm (Fin (r + 1))) :
    lift ((powerMonomialLiftData e hp he).weylLift
      (coordinatePermutationEmbedding (intervalCoordinateEmbedding a ha) w)) =
      (powerMonomialLiftData e hq he).weylLift
        (coordinatePermutationEmbedding (intervalCoordinateEmbedding b hb) w) := by
  let L := powerMonomialLiftData e hp he
  let M := powerMonomialLiftData e hq he
  change lift (L.weylLift _) = M.weylLift _
  rw [← L.simpleWeylLiftWord_eq_weylLift (powerSimpleWeyl_satisfiesBraidRelations e hp he hcp hkp)
    (intervalWeylWord_prod a ha w) (intervalWeylWord_length a ha w),
    ← M.simpleWeylLiftWord_eq_weylLift (powerSimpleWeyl_satisfiesBraidRelations e hq he hcq hkq)
      (intervalWeylWord_prod b hb w) (intervalWeylWord_length b hb w)]
  rw [map_list_prod, intervalWeylWord, intervalWeylWord, List.map_map, List.map_map, List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro i _
  have h₁ : f (intervalSimpleIndex a ha i).castSucc = (intervalSimpleIndex b hb i).castSucc := hf i.castSucc
  have h₂ : f (intervalSimpleIndex a ha i).succ = (intervalSimpleIndex b hb i).succ := hf i.succ
  let j := intervalSimpleIndex a ha i
  let k := intervalSimpleIndex b hb i
  change lift (rootWeylPowerLift e hp j.castSucc j.succ (Fin.castSucc_lt_succ (i := j)).ne (-1)) =
    rootWeylPowerLift e hq k.castSucc k.succ (Fin.castSucc_lt_succ (i := k)).ne (-1)
  have h := map_slCoordinateRootWeylPowerLift f lift hlift e hq hcq hkq hp
    (Fin.castSucc_lt_succ (i := j)).ne (-1)
  convert h using 2 <;> first | exact h₁.symm | exact h₂.symm

end Lift

end Langlands.KazhdanPatterson
