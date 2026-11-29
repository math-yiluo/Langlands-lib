import Langlands.Covering.KazhdanPatterson.RealSpinBruhat

/-! # The real double cover over two disjoint transpositions -/

namespace Langlands.KazhdanPatterson

open KTheory (realQuadraticHilbertSymbol realQuadraticHilbertSymbol_eq_neg_one_iff
  realQuadraticNegOne coe_realQuadraticNegOne)
open GeneralLinear (determinant permutation permutation_entry)

attribute [local instance] trivialCoefficientAction

private theorem glCoordinateEmbedding_permutation {m n : ℕ} {R : Type*} [CommRing R]
    (I : Fin m ↪ Fin n) (w : Equiv.Perm (Fin m)) :
    glCoordinateEmbedding I (permutation m R w) = permutation n R (coordinatePermutationEmbedding I w) := by
  classical
  let e := coordinateSumEquiv I
  apply Units.ext
  ext i j
  obtain ⟨i, rfl⟩ := e.surjective i
  obtain ⟨j, rfl⟩ := e.surjective j
  change (Matrix.fromBlocks (permutation m R w).val 0 0 1).reindex e e (e i) (e j) =
    permutation n R (coordinatePermutationEmbedding I w) (e i) (e j)
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, e.symm_apply_apply, e.symm_apply_apply, permutation_entry]
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      simp only [e, coordinateSumEquiv_inl, coordinatePermutationEmbedding_apply_inside,
        Matrix.fromBlocks_apply₁₁, permutation_entry, I.injective.eq_iff]
    | inr j =>
      have hj : (j : Fin n) ∉ Set.range I := j.property
      have hji : (j : Fin n) ≠ I i := fun h => hj ⟨i, h.symm⟩
      simp only [e, coordinateSumEquiv_inl, coordinateSumEquiv_inr,
        coordinatePermutationEmbedding_apply_outside I w hj, Matrix.fromBlocks_apply₁₂,
        Matrix.zero_apply, ite_eq_right hji]
  | inr i =>
    cases j with
    | inl j =>
      have hij : I (w j) ≠ (i : Fin n) := fun h => i.property ⟨w j, h⟩
      simp only [e, coordinateSumEquiv_inl, coordinateSumEquiv_inr,
        coordinatePermutationEmbedding_apply_inside, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, ite_eq_right hij]
    | inr j =>
      have hj : (j : Fin n) ∉ Set.range I := j.property
      simp only [e, coordinateSumEquiv_inr, coordinatePermutationEmbedding_apply_outside I w hj,
        Matrix.fromBlocks_apply₂₂, Matrix.one_apply, Subtype.coe_inj, eq_comm]

/-- The BLS representative of the real double cover restricted to permutation matrices. -/
noncomputable def realSpinPermutationCocycle (r : ℕ) (c : ℤ) :
    CentralTwoCocycle (Equiv.Perm (Fin r)) (rootsOfUnity 2 ℝ) :=
  (realSpinBruhatKPCocycle r c).pullback (permutation r ℝ)

private def swap₂ : Equiv.Perm (Fin 2) := Equiv.swap 0 1

private theorem det_swap₂_negative : (determinant (permutation 2 ℝ swap₂) : ℝ) < 0 := by
  change (permutation 2 ℝ swap₂).val.det < 0
  rw [GeneralLinear.permutation_coe, Matrix.det_permutation, map_inv, swap₂,
    Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
  norm_num

local notation "w" => (Equiv.swap (0 : Fin 4) 1)
local notation "v" => (Equiv.swap (2 : Fin 4) 3)

set_option maxRecDepth 3000 in
/-- The two ordered values on the first and second coordinate transpositions. -/
theorem realSpinPermutationCocycle_disjointSwaps (c : ℤ) :
    realSpinPermutationCocycle 4 c (w, v) = realQuadraticNegOne ^ (c + 1) ∧
    realSpinPermutationCocycle 4 c (v, w) = realQuadraticNegOne ^ c := by
  let P := permutation 2 ℝ swap₂
  let I : Fin 2 ↪ Fin 4 := intervalCoordinateEmbedding 0 (by decide)
  let J : Fin 2 ↪ Fin 4 := intervalCoordinateEmbedding 2 (by decide)
  have hI : glCoordinateEmbedding I P = permutation 4 ℝ w := by
    rw [glCoordinateEmbedding_permutation, swap₂, coordinatePermutationEmbedding_swap]
    rfl
  have hJ : glCoordinateEmbedding J P = permutation 4 ℝ v := by
    rw [glCoordinateEmbedding_permutation, swap₂, coordinatePermutationEmbedding_swap]
    rfl
  have hH : crossDeterminantPairing 2 2 realQuadraticHilbertSymbol P P = realQuadraticNegOne :=
    (realQuadraticHilbertSymbol_eq_neg_one_iff _ _).mpr ⟨det_swap₂_negative, det_swap₂_negative⟩
  have h := realSpinBruhatKPCocycle_separatedIntervals (r := 4) (s := 1) (t := 1)
    0 2 (by decide) (by decide) (by decide) c P P
  dsimp only at h
  rw [hH] at h
  simp only [realSpinPermutationCocycle, CentralTwoCocycle.pullback_apply, ← hI, ← hJ]
  exact h

/-- At twist zero the two orders give minus one and one. -/
theorem realSpinPermutationCocycle_disjointSwaps_zero :
    realSpinPermutationCocycle 4 0 (w, v) = realQuadraticNegOne ∧
    realSpinPermutationCocycle 4 0 (v, w) = 1 := by
  simpa only [zero_add, zpow_one, zpow_zero] using realSpinPermutationCocycle_disjointSwaps 0

/-- The ratio of the two values is independent of the determinant twist. -/
theorem realSpinPermutationCocycle_disjointSwaps_ratio (c : ℤ) :
    realSpinPermutationCocycle 4 c (w, v) / realSpinPermutationCocycle 4 c (v, w) = realQuadraticNegOne := by
  obtain ⟨h₁, h₂⟩ := realSpinPermutationCocycle_disjointSwaps c
  rw [h₁, h₂, zpow_add, zpow_one, mul_comm, mul_div_cancel_right]

/-- A cocycle with the printed permutation rule cannot differ by a central coboundary. -/
theorem isEmpty_mapData_of_printedPermutationRule (c : ℤ)
    (τ : CentralTwoCocycle (Equiv.Perm (Fin 4)) (rootsOfUnity 2 ℝ))
    (hτ : ∀ u u', τ (u, u') = 1) :
    IsEmpty (NormalizedTwoCocycle.MapData (realSpinPermutationCocycle 4 c) τ
      (MonoidHom.id _) (MonoidHom.id _)) := by
  refine ⟨fun m => ?_⟩
  have hcomm : w * v = v * w :=
    (Equiv.Perm.disjoint_swap_swap (by decide : ([(0 : Fin 4), 1, 2, 3]).Nodup)).commute.eq
  have h₁ := m.compatible w v
  have h₂ := m.compatible v w
  change realSpinPermutationCocycle 4 c (w, v) * m.cochain (w * v) =
    m.cochain w * m.cochain v * τ (w, v) at h₁
  change realSpinPermutationCocycle 4 c (v, w) * m.cochain (v * w) =
    m.cochain v * m.cochain w * τ (v, w) at h₂
  rw [hτ w v, mul_one, hcomm, mul_comm (m.cochain w)] at h₁
  rw [hτ v w, mul_one] at h₂
  have heq := mul_right_cancel (h₁.trans h₂.symm)
  have hr := realSpinPermutationCocycle_disjointSwaps_ratio c
  rw [heq, div_self'] at hr
  have hsign := congrArg (fun a : rootsOfUnity 2 ℝ => ((a : ℝˣ) : ℝ)) hr
  norm_num [coe_realQuadraticNegOne] at hsign

end Langlands.KazhdanPatterson
