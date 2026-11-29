import Langlands.Covering.KazhdanPatterson.CorootConcatenation

/-! # The descending coroot product across a coordinate interval -/

namespace Langlands.KazhdanPatterson

open Matrix (SpecialLinearGroup)

/-- The `l` simple coroots with left endpoint at `a`, in descending order. -/
def corootInterval (r a l : ℕ) (h : a + l ≤ r) : List (Fin r) :=
  (List.ofFn fun i : Fin l => (⟨a + i, by have := i.isLt; omega⟩ : Fin r)).reverse

@[simp]
theorem corootInterval_length (r a l : ℕ) (h : a + l ≤ r) :
    (corootInterval r a l h).length = l := by
  simp [corootInterval]

@[simp]
theorem corootInterval_zero (r a : ℕ) (h : a + 0 ≤ r) : corootInterval r a 0 h = [] := by
  simp [corootInterval]

theorem corootInterval_succ (r a l : ℕ) (h : a + (l + 1) ≤ r) :
    corootInterval r a (l + 1) h = ⟨a + l, by omega⟩ :: corootInterval r a l (by omega) := by
  unfold corootInterval
  rw [List.ofFn_succ']
  simp [List.concat_eq_append]

variable {r : ℕ} {F W : Type*} [Field F] [Group W] {q : W →* SpecialLinearGroup (Fin (r + 1)) F}
  (e : ℕ) (hq : Function.Surjective q) (he : (e : F) ≠ 0)
  (hc : q.ker ≤ Subgroup.center W) (hk : ∀ z ∈ q.ker, z ^ e = 1)

local notation "M" => powerMonomialLiftData e hq he

include hc hk in
/-- The descending product of simple-coroot lifts expands the coroot between its endpoints. -/
theorem corootInterval_prod (a l : ℕ) (h : a + (l + 1) ≤ r) (x : Fˣ) :
    ((corootInterval r a (l + 1) h).map (fun i => (M).simpleCoroot i x)).prod =
      rootCorootPowerLift e hq (i := ⟨a, by omega⟩) (j := ⟨a + (l + 1), by omega⟩)
        (by intro hc; exact (show a ≠ a + (l + 1) by omega) (congrArg Fin.val hc)) x := by
  induction l with
  | zero =>
    rw [corootInterval_succ, corootInterval_zero, List.map_singleton, List.prod_singleton]
    rfl
  | succ l ih =>
    rw [corootInterval_succ, List.map_cons, List.prod_cons, ih]
    exact (rootCorootPowerLift_concat e hq he hc hk
      (i := ⟨a, by omega⟩) (j := ⟨a + (l + 1), by omega⟩) (k := ⟨a + (l + 2), by omega⟩)
      (by intro hc; exact (show a ≠ a + (l + 1) by omega) (congrArg Fin.val hc))
      (by intro hc; exact (show a + (l + 1) ≠ a + (l + 2) by omega) (congrArg Fin.val hc)) _ x).symm

private theorem list_prod_mul_central {I : Type*} (ys : List I) (f : I → W) (z : W)
    (hz : z ∈ Subgroup.center W) :
    (ys.map fun i => f i * z).prod = (ys.map f).prod * z ^ ys.length := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    simp only [List.map_cons, List.prod_cons, ih, List.length_cons, pow_succ']
    calc
      _ = f y * ((z * (ys.map f).prod) * z ^ ys.length) := by simp only [mul_assoc]
      _ = _ := by
        rw [← Subgroup.mem_center_iff.mp hz (ys.map f).prod]
        simp only [mul_assoc]

include hc hk in
/-- Each simple correction supplies one copy of the common central value, with the exact
exponent equal to the number of steps in the interval. -/
theorem correctedCorootInterval_prod (a l : ℕ) (h : a + (l + 1) ≤ r) (x : Fˣ) (z : q.ker)
    (hz : ∀ i, (M).simpleCorootDefect i x x = z) :
    ((corootInterval r a (l + 1) h).map (fun i => (M).correctedCorootLift i x)).prod =
      rootCorootPowerLift e hq (i := ⟨a, by omega⟩) (j := ⟨a + (l + 1), by omega⟩)
        (by intro hc; exact (show a ≠ a + (l + 1) by omega) (congrArg Fin.val hc)) x * z.val ^ (l + 1) := by
  simp_rw [MonomialLiftData.correctedCorootLift, hz]
  rw [list_prod_mul_central _ _ _ (hc z.property), corootInterval_length,
    corootInterval_prod e hq he hc hk]

end Langlands.KazhdanPatterson
