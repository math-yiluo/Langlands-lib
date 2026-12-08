import Langlands.Analysis.RationalPolyhedron
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Max–min of rational affine functions on a compact rational polyhedron

For finitely many affine functions `g_k y = β k + ∑ i, α k i * y i` with rational
coefficients on a nonempty compact rational polyhedron `P`, the function `min_k g_k`
attains its maximum on `P` at a point with rational coordinates
(`exists_ratCast_maxMin_rationalPolyhedron`).

The proof cuts `P` into the pieces `P_k = P ∩ {g_k ≤ g_j for all j}`, which are again
rational polyhedra. On a nonempty piece, `exists_ratCast_isMaxOn_rationalPolyhedron`
maximizes the linear part of `g_k` at a rational point, and the best of these finitely many
points is the required one.
-/

noncomputable section

open Matrix Set

namespace Langlands

variable {m n ι : Type*} [Fintype n]

/-- Membership in a rational polyhedron, row by row. -/
theorem mem_rationalPolyhedron_iff {A : Matrix m n ℚ} {b : m → ℚ} {y : n → ℝ} :
    y ∈ rationalPolyhedron A b ↔ ∀ r, ∑ j, (A r j : ℝ) * y j ≤ (b r : ℝ) := by
  simp [rationalPolyhedron, Matrix.mulVec, dotProduct, Pi.le_def]

/-- The piece of `rationalPolyhedron A b` on which the `k`-th rational affine function
`y ↦ β k + ∑ i, α k i * y i` is the least of the family is again a rational polyhedron:
add the rows `α k - α j` with right-hand sides `β j - β k`. -/
theorem mem_rationalPolyhedron_fromRows_iff {A : Matrix m n ℚ} {b : m → ℚ}
    (α : ι → n → ℚ) (β : ι → ℚ) (k : ι) (y : n → ℝ) :
    y ∈ rationalPolyhedron (Matrix.fromRows A fun j i => α k i - α j i)
        (Sum.elim b fun j => β j - β k) ↔
      y ∈ rationalPolyhedron A b ∧
        ∀ j, (β k : ℝ) + ∑ i, (α k i : ℝ) * y i ≤ (β j : ℝ) + ∑ i, (α j i : ℝ) * y i := by
  rw [mem_rationalPolyhedron_iff, mem_rationalPolyhedron_iff, Sum.forall]
  refine and_congr Iff.rfl (forall_congr' fun j => ?_)
  show ∑ i, ((α k i - α j i : ℚ) : ℝ) * y i ≤ ((β j - β k : ℚ) : ℝ) ↔ _
  simp only [Rat.cast_sub, sub_mul, Finset.sum_sub_distrib]
  constructor <;> intro h <;> linarith

/-- On a nonempty compact rational polyhedron, the minimum of finitely many affine functions
with rational coefficients attains its maximum at a point with rational coordinates: there is
such a point `q` with `min_k g_k y ≤ min_j g_j q` for every `y` of the polyhedron, written
without `min` as `∃ k, ∀ j, g_k y ≤ g_j q`. -/
theorem exists_ratCast_maxMin_rationalPolyhedron [Fintype m] [Fintype ι] [Nonempty ι]
    {A : Matrix m n ℚ} {b : m → ℚ} (hc : IsCompact (rationalPolyhedron A b))
    (hne : (rationalPolyhedron A b).Nonempty) (α : ι → n → ℚ) (β : ι → ℚ) :
    ∃ q : n → ℚ, (fun i => (q i : ℝ)) ∈ rationalPolyhedron A b ∧
      ∀ y ∈ rationalPolyhedron A b, ∃ k, ∀ j,
        (β k : ℝ) + ∑ i, (α k i : ℝ) * y i ≤ (β j : ℝ) + ∑ i, (α j i : ℝ) * (q i : ℝ) := by
  classical
  let g : ι → (n → ℝ) → ℝ := fun k y => (β k : ℝ) + ∑ i, (α k i : ℝ) * y i
  let P := rationalPolyhedron A b
  let Q : ι → Set (n → ℝ) := fun k =>
    rationalPolyhedron (Matrix.fromRows A fun j i => α k i - α j i)
      (Sum.elim b fun j => β j - β k)
  have hQ : ∀ k y, y ∈ Q k ↔ y ∈ P ∧ ∀ j, g k y ≤ g j y := fun k y =>
    mem_rationalPolyhedron_fromRows_iff α β k y
  have hQc : ∀ k, IsCompact (Q k) := fun k =>
    hc.of_isClosed_subset (isClosed_rationalPolyhedron _ _) fun y hy => ((hQ k y).1 hy).1
  -- the linear part of `g k`
  let f : ι → (n → ℝ) →L[ℝ] ℝ := fun k => LinearMap.toContinuousLinearMap
    { toFun := fun y => ∑ i, (α k i : ℝ) * y i
      map_add' := fun y z => by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun t y => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring }
  have hf : ∀ k y, f k y = ∑ i, (α k i : ℝ) * y i := fun _ _ => rfl
  have hopt : ∀ k, (Q k).Nonempty → ∃ q : n → ℚ, (fun i => (q i : ℝ)) ∈ Q k ∧
      ∀ y ∈ Q k, g k y ≤ g k fun i => (q i : ℝ) := by
    intro k hk
    obtain ⟨q, hq, hmax⟩ := exists_ratCast_isMaxOn_rationalPolyhedron (hQc k) hk (f k)
    refine ⟨q, hq, fun y hy => ?_⟩
    have h := hmax y hy
    rw [hf, hf] at h
    change (β k : ℝ) + _ ≤ (β k : ℝ) + _
    linarith
  choose! q hqQ hqmax using hopt
  -- every point of `P` lies in the piece of a function that is least there
  have hpiece : ∀ y ∈ P, ∃ k, y ∈ Q k := by
    intro y hy
    obtain ⟨k, -, hk⟩ :=
      Finset.univ.exists_min_image (fun k => g k y) Finset.univ_nonempty
    exact ⟨k, (hQ k y).2 ⟨hy, fun j => hk j (Finset.mem_univ j)⟩⟩
  let K := Finset.univ.filter fun k => (Q k).Nonempty
  have hKne : K.Nonempty := by
    obtain ⟨y, hy⟩ := hne
    obtain ⟨k, hk⟩ := hpiece y hy
    exact ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _, y, hk⟩⟩
  obtain ⟨k₀, hk₀K, hk₀⟩ := K.exists_max_image (fun k => g k fun i => (q k i : ℝ)) hKne
  have hk₀ne : (Q k₀).Nonempty := (Finset.mem_filter.1 hk₀K).2
  have hq₀ := (hQ k₀ _).1 (hqQ k₀ hk₀ne)
  refine ⟨q k₀, hq₀.1, fun y hy => ?_⟩
  obtain ⟨k, hk⟩ := hpiece y hy
  have hkne : (Q k).Nonempty := ⟨y, hk⟩
  refine ⟨k, fun j => ?_⟩
  calc g k y ≤ g k fun i => (q k i : ℝ) := hqmax k hkne y hk
    _ ≤ g k₀ fun i => (q k₀ i : ℝ) := hk₀ k (Finset.mem_filter.2 ⟨Finset.mem_univ _, hkne⟩)
    _ ≤ g j fun i => (q k₀ i : ℝ) := hq₀.2 j

end Langlands
