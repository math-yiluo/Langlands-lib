import Langlands.Covering.KazhdanPatterson.CoordinateUnipotentLifts
import Langlands.Covering.KazhdanPatterson.CorootInterval
import Langlands.Covering.KazhdanPatterson.IntervalPermutations

/-! # Corrected torus lifts under interval insertion with a determinant coordinate -/

namespace Langlands.KazhdanPatterson

open Matrix (SpecialLinearGroup)

private theorem corootInterval_append (r a m n : ℕ) (h : a + (m + n) ≤ r) :
    corootInterval r a (m + n) h =
      corootInterval r (a + m) n (by omega) ++ corootInterval r a m (by omega) := by
  induction n with
  | zero => simp
  | succ n ih =>
    change corootInterval r a ((m + n) + 1) h = _
    rw [corootInterval_succ, corootInterval_succ, ih, List.cons_append]
    congr 1
    exact Fin.ext (Nat.add_assoc a m n).symm

private theorem corootInterval_map (r a m : ℕ) (h : a + m ≤ r) :
    corootInterval r a m h = (corootInterval m 0 m (by simp)).map (intervalCoordinateEmbedding a h) := by
  unfold corootInterval
  rw [List.map_reverse, List.map_ofFn]
  congr 1
  apply congrArg List.ofFn
  funext i
  apply Fin.ext
  simp

private theorem corootInterval_mem {r a m : ℕ} (h : a + m ≤ r) {i : Fin r}
    (hi : i ∈ corootInterval r a m h) : a ≤ i.val ∧ i.val < a + m := by
  rw [corootInterval_map, List.mem_map] at hi
  obtain ⟨j, _, rfl⟩ := hi
  exact (mem_range_intervalCoordinateEmbedding a h _).mp ⟨j, rfl⟩

variable {r s : ℕ} {F : Type*} [Field F] (a : ℕ) (h : a + (r + 1) ≤ s)

local notation "I" => (intervalCoordinateEmbedding a h)
local notation "J" => (determinantCoordinateEmbedding (intervalCoordinateEmbedding a h))

/-- The determinant-one coroot parameters extended to a larger block of coordinates.
Before the block they are one. From the final block position to the determinant
position they repeat the final small coroot parameter. -/
def intervalCorootParameters (x : Fin (r + 1) → Fˣ) (i : Fin s) : Fˣ :=
  if h₁ : a ≤ i.val then
    if h₂ : i.val < a + r then x (Fin.castSucc ⟨i.val - a, by omega⟩)
    else x (Fin.last r)
  else 1

variable {W V : Type*} [Group W] [Group V]
  {p : W →* SpecialLinearGroup (Fin (r + 2)) F} {q : V →* SpecialLinearGroup (Fin (s + 1)) F}
  (lift : W →* V)
  (hlift : q.comp lift = (slCoordinateEmbedding (determinantCoordinateEmbedding
    (intervalCoordinateEmbedding a h))).comp p)
  (e : ℕ) (he : (e : F) ≠ 0) (hp : Function.Surjective p) (hq : Function.Surjective q)
  (hc : q.ker ≤ Subgroup.center V) (hk : ∀ z ∈ q.ker, z ^ e = 1)

local notation "L" => (powerMonomialLiftData e hp he)
local notation "M" => (powerMonomialLiftData e hq he)

include hlift hc hk in
private theorem map_interval_rootCoroot {i j : Fin (r + 2)} (hij : i ≠ j)
    {k l : Fin (s + 1)} (hkl : k ≠ l) (hi : J i = k) (hj : J j = l) (x : Fˣ) :
    lift (rootCorootPowerLift e hp hij x) = rootCorootPowerLift e hq hkl x := by
  subst k
  subst l
  simp only [rootCorootPowerLift, map_mul, map_inv,
    map_slCoordinateRootWeylPowerLift J lift hlift e hq hc hk hp]

include hlift hc hk in
private theorem map_interval_simpleCoroot (i : Fin r) (x : Fˣ) :
    lift ((L).simpleCoroot i.castSucc x) = (M).simpleCoroot (I i.castSucc) x := by
  let j := I i.castSucc
  have h₁ : J i.castSucc.castSucc = j.castSucc := determinantCoordinateEmbedding_castSucc I i.castSucc
  have h₂ : J i.castSucc.succ = j.succ := by
    rw [← Fin.castSucc_succ, determinantCoordinateEmbedding_castSucc]
    rfl
  simpa only [rootCorootPowerLift_simple e he hp, rootCorootPowerLift_simple e he hq] using
    map_interval_rootCoroot a h lift hlift e hp hq hc hk
      (Fin.castSucc_lt_succ (i := i.castSucc)).ne (Fin.castSucc_lt_succ (i := j)).ne h₁ h₂ x

include hlift hc hk in
private theorem map_interval_correctedCoroot (i : Fin r) (x : Fˣ) :
    lift ((L).correctedCorootLift i.castSucc x) = (M).correctedCorootLift (I i.castSucc) x := by
  simp only [MonomialLiftData.correctedCorootLift, MonomialLiftData.simpleCorootDefect,
    map_mul, map_inv, map_interval_simpleCoroot a h lift hlift e he hp hq hc hk]

private theorem torusLift_eq_interval {n : ℕ} {G : Type*} [Group G]
    {q₀ : G →* SpecialLinearGroup (Fin (n + 1)) F} (D : MonomialLiftData q₀)
    (x : Fin n → Fˣ) :
    D.torusLift (slDiagonalCorootEquiv n F x) =
      ((corootInterval n 0 n (by simp)).map fun i => D.correctedCorootLift i (x i)).prod := by
  rw [MonomialLiftData.torusLift, MulEquiv.symm_apply_apply, corootInterval, List.map_reverse, List.map_ofFn]
  simp only [Function.comp_def, Nat.zero_add]
  rfl

private theorem torusLift_eq_corrected_intervals (x : Fin (r + 1) → Fˣ) :
    (M).torusLift (slDiagonalCorootEquiv s F (intervalCorootParameters a x)) =
      ((corootInterval s (a + r) (s - (a + (r + 1)) + 1) (by omega)).map
        (fun i => (M).correctedCorootLift i (x (Fin.last r)))).prod *
      ((corootInterval r 0 r (by simp)).map (fun i => (M).correctedCorootLift
        (I i.castSucc) (x i.castSucc))).prod := by
  rw [torusLift_eq_interval]
  have hsplit : s = (a + r) + (s - (a + (r + 1)) + 1) := by omega
  have hall : corootInterval s 0 s (by simp) =
      corootInterval s (a + r) (s - (a + (r + 1)) + 1) (by omega) ++
      corootInterval s a r (by omega) ++ corootInterval s 0 a (by omega) := by
    have hwhole : corootInterval s 0 ((a + r) + (s - (a + (r + 1)) + 1)) (by omega) =
        corootInterval s (a + r) (s - (a + (r + 1)) + 1) (by omega) ++
          corootInterval s 0 (a + r) (by omega) := by
      simpa only [Nat.zero_add] using
        corootInterval_append s 0 (a + r) (s - (a + (r + 1)) + 1) (by omega)
    have hpart : corootInterval s 0 (a + r) (by omega) =
        corootInterval s a r (by omega) ++ corootInterval s 0 a (by omega) := by
      simpa only [Nat.zero_add] using corootInterval_append s 0 a r (by omega)
    calc
      _ = corootInterval s 0 ((a + r) + (s - (a + (r + 1)) + 1)) (by omega) := by congr
      _ = _ := by rw [hwhole, hpart, List.append_assoc]
  rw [hall, List.map_append, List.map_append, List.prod_append, List.prod_append]
  have hbefore : ((corootInterval s 0 a (by omega)).map fun i =>
      (M).correctedCorootLift i (intervalCorootParameters a x i)).prod = 1 := by
    apply List.prod_eq_one
    intro y hy
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
    have hi' := (corootInterval_mem (by omega) hi).2
    rw [intervalCorootParameters, dite_eq_right (by omega), MonomialLiftData.correctedCorootLift_one]
  rw [hbefore, mul_one]
  congr 1
  · apply congrArg List.prod
    apply List.map_congr_left
    intro i hi
    have hi' := (corootInterval_mem (by omega) hi).1
    rw [intervalCorootParameters, dite_eq_left (by omega), dite_eq_right (by omega)]
  · rw [corootInterval_map, List.map_map]
    apply congrArg List.prod
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_def]
    have h₁ : a ≤ a + i.val := by omega
    have h₂ : a + i.val < a + r := by omega
    have h₃ : (⟨a + i.val - a, by omega⟩ : Fin r) = i := by apply Fin.ext; simp
    change (M).correctedCorootLift (I i.castSucc) (intervalCorootParameters a x (I i.castSucc)) = _
    simp only [intervalCorootParameters, intervalCoordinateEmbedding_val, Fin.val_castSucc,
      dite_eq_left h₁, dite_eq_left h₂, h₃]

variable (z : Fˣ → q.ker)
  (hz : ∀ i x, (powerMonomialLiftData e hq he).simpleCorootDefect i x x = z x)
  (hzlast : ∀ x, lift ((powerMonomialLiftData e hp he).simpleCorootDefect (Fin.last r) x x).val = (z x).val)

include hlift hc hk hz hzlast in
/-- The extra corrected factors between the last block coordinate and the determinant
coordinate contribute one central factor per skipped coordinate. -/
theorem intervalTorusLift_eq (x : Fin (r + 1) → Fˣ) :
    (M).torusLift (slDiagonalCorootEquiv s F (intervalCorootParameters a x)) =
      (z (x (Fin.last r))).val ^ (s - (a + (r + 1))) * lift ((L).torusLift (slDiagonalCorootEquiv (r + 1) F x)) := by
  let k := s - (a + (r + 1))
  let y := x (Fin.last r)
  let c := z y
  have hk' : a + r + (k + 1) = s := by dsimp [k]; omega
  have h₁ : J (Fin.last r).castSucc = (⟨a + r, by omega⟩ : Fin (s + 1)) :=
    determinantCoordinateEmbedding_castSucc I _
  have h₂ : J (Fin.last r).succ = (⟨a + r + (k + 1), by omega⟩ : Fin (s + 1)) := by
    rw [Fin.succ_last, determinantCoordinateEmbedding_last]
    exact Fin.ext hk'.symm
  have hlong : ((corootInterval s (a + r) (k + 1) (by omega)).map
      (fun i => (M).correctedCorootLift i y)).prod = lift ((L).simpleCoroot (Fin.last r) y) * c.val ^ (k + 1) := by
    rw [correctedCorootInterval_prod e hq he hc hk _ _ _ y c (fun i => hz i y)]
    congr 1
    symm
    refine map_interval_rootCoroot a h lift hlift e hp hq hc hk
      (Fin.castSucc_lt_succ (i := Fin.last r)).ne _ h₁ h₂ y
  have hshort : corootInterval (r + 1) 0 r (by omega) =
      (corootInterval r 0 r (by simp)).map Fin.castSucc := by
    rw [corootInterval_map]
    congr 1
    funext i
    exact Fin.ext (Nat.zero_add i.val)
  have hsmall : (L).torusLift (slDiagonalCorootEquiv (r + 1) F x) =
      (L).correctedCorootLift (Fin.last r) y *
        ((corootInterval r 0 r (by simp)).map (fun i => (L).correctedCorootLift i.castSucc (x i.castSucc))).prod := by
    rw [torusLift_eq_interval, corootInterval_succ, List.map_cons, List.prod_cons, hshort, List.map_map]
    simp only [Fin.last, y, Function.comp_def, Nat.zero_add]
  have hcorrected : lift ((L).correctedCorootLift (Fin.last r) y) =
      lift ((L).simpleCoroot (Fin.last r) y) * c.val := by
    rw [MonomialLiftData.correctedCorootLift, map_mul lift, hzlast]
  rw [torusLift_eq_corrected_intervals a h e he hq, hlong, hsmall, map_mul lift, map_list_prod, List.map_map]
  simp only [Function.comp_def, map_interval_correctedCoroot a h lift hlift e he hp hq hc hk]
  rw [hcorrected]
  have hcentral : Commute (lift ((L).simpleCoroot (Fin.last r) y)) c.val :=
    Subgroup.mem_center_iff.mp (hc c.property) _
  rw [pow_succ, ← mul_assoc (lift ((L).simpleCoroot (Fin.last r) y)), (hcentral.pow_right k).eq]
  simp only [mul_assoc, k, c, y]

include hlift hc hk hz hzlast in
/-- The extended coroot parameters give the inserted diagonal. -/
theorem intervalTorusLift_projects (x : Fin (r + 1) → Fˣ) :
    (slDiagonalCorootEquiv s F (intervalCorootParameters a x)).val =
      slCoordinateEmbedding J (slDiagonalCorootEquiv (r + 1) F x).val := by
  have hq' := congrArg q (intervalTorusLift_eq a h lift hlift e he hp hq hc hk z hz hzlast x)
  rw [MonomialLiftData.torusLift_projects, map_mul, map_pow,
    MonoidHom.mem_ker.mp (z _).property, one_pow, one_mul] at hq'
  change _ = (q.comp lift) _ at hq'
  rw [hlift, MonoidHom.comp_apply, MonomialLiftData.torusLift_projects] at hq'
  exact hq'

end Langlands.KazhdanPatterson
