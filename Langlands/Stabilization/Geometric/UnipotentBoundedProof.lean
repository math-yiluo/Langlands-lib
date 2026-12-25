import Langlands.Stabilization.Geometric.UnipotentBounded
import Langlands.GroupScheme.AffineLinearEmbeddingProof
import Langlands.GroupScheme.Rational.MatrixEntryBoundedCompactness
import Langlands.Global.IntegralFiniteAdeles

noncomputable section

open _root_.AlgebraicGeometry Topology MulOpposite
open Langlands.GroupScheme Langlands.Global Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj Matrix

universe u

namespace Langlands.Stabilization.Geometric

section Powers

variable {k : Type u} [Field k] [TopologicalSpace k] [IsTopologicalRing k]
    {n : ℕ}

private theorem compact_npowers (O : Set k) (hc : IsCompact O) (ho : ∀ n : ℕ, (n : k) ∈ O)
    (A : Matrix (Fin n) (Fin n) k) (h : IsNilpotent (A - 1)) :
    ∃ s : Set (Matrix (Fin n) (Fin n) k), IsCompact s ∧ ∀ m : ℕ, A ^ m ∈ s := by
  obtain ⟨d, hd⟩ := h
  let N := A - 1
  let P (c : ℕ → k) := ∑ i ∈ Finset.range d, c i • N ^ i
  have hP : Continuous P := continuous_finsetSum _ fun i _ =>
    (continuous_apply i).smul continuous_const
  refine ⟨_, (isCompact_univ_pi (fun _ : ℕ => hc)).image hP, fun m => ?_⟩
  refine ⟨fun i => (m.choose i : k), fun _ _ => ho _, ?_⟩
  let b (i : ℕ) := N ^ i * (m.choose i : Matrix (Fin n) (Fin n) k)
  have eq : A ^ m = ∑ i ∈ Finset.range (m + 1), b i := by
    rw [show A = N + 1 from (sub_add_cancel _ _).symm, (Commute.one_right N).add_pow]
    simp only [one_pow, mul_one, b]
  rw [eq]
  have he : P (fun i => (m.choose i : k)) = ∑ i ∈ Finset.range d, b i := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul, Nat.cast_comm]
  rw [he]
  rcases le_total d (m + 1) with hle | hle
  · apply Finset.sum_subset (Finset.range_mono hle)
    intro i _ hi
    rw [Finset.mem_range, not_lt] at hi
    simp only [b, N, pow_eq_zero_of_le hi hd, zero_mul]
  · symm
    apply Finset.sum_subset (Finset.range_mono hle)
    intro i _ hi
    rw [Finset.mem_range, not_lt] at hi
    simp [b, Nat.choose_eq_zero_of_lt (show m < i from hi)]

private theorem compact_zpowers_matrix (O : Set k) (hc : IsCompact O) (ho : ∀ n : ℕ, (n : k) ∈ O)
    (A : (Matrix (Fin n) (Fin n) k)ˣ) (h : IsNilpotent (A.val - 1)) :
    ∃ s : Set (Matrix (Fin n) (Fin n) k), IsCompact s ∧ ∀ m : ℤ, (A ^ m).val ∈ s := by
  have hc' : Commute A.inv A.val := by
    change A.inv * A.val = A.val * A.inv
    rw [A.inv_val, A.val_inv]
  have hi : IsNilpotent (A.inv - 1) := by
    have hn := (hc'.sub_right (Commute.one_right _)).isNilpotent_mul_left h
    rw [mul_sub, A.inv_val, mul_one] at hn
    simpa using hn.neg
  obtain ⟨s, hs, hp⟩ := compact_npowers O hc ho A.val h
  obtain ⟨t, ht, hq⟩ := compact_npowers O hc ho A.inv hi
  refine ⟨s ∪ t, hs.union ht, fun m => ?_⟩
  obtain ⟨l, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · rw [zpow_natCast, Units.val_pow_eq_pow_val]
    exact Or.inl (hp l)
  · rw [← inv_zpow', zpow_natCast, Units.val_pow_eq_pow_val]
    exact Or.inr (hq l)

variable [CharZero k] [T2Space k] {C : Component k} {x : C.points}

theorem Component.IsBoundedPoint.exists_compact_subgroup (hx : C.IsBoundedPoint x) :
    letI := C.pointTopology
    ∃ K : Subgroup C.points, IsCompact (K : Set C.points) ∧ x ∈ K := by
  let := C.pointTopology
  have := C.isTopologicalGroup_points
  let := C.reductive.isAffineHom
  let := C.reductive.smooth
  let := isAffine_of_isAffineHom C.G.X.hom
  have : T2Space C.points := rationalPoint_t2Space k C.G
  obtain ⟨s, hs, h⟩ := hx
  refine ⟨(Subgroup.zpowers x).topologicalClosure, ?_,
    (Subgroup.zpowers x).le_topologicalClosure (Subgroup.mem_zpowers x)⟩
  rw [Subgroup.topologicalClosure_coe, Subgroup.coe_zpowers]
  exact hs.closure_of_subset (Set.range_subset_iff.mpr h)

theorem Component.Unipotent.isBoundedPoint (hx : C.Unipotent x)
    (O : Set k) (hc : IsCompact O) (ho : ∀ n : ℕ, (n : k) ∈ O) : C.IsBoundedPoint x := by
  let := C.pointTopology
  let := C.reductive.isAffineHom
  let := C.reductive.smooth
  let := isAffine_of_isAffineHom C.G.X.hom
  obtain ⟨n, ρ, hρ⟩ := affineLinearEmbeddingStatement k C.G inferInstance inferInstance
  obtain ⟨s, hs, h⟩ := compact_zpowers_matrix O hc ho (ρ.rationalMatrix x) (hx n ρ)
  let e := Units.embedProduct (Matrix (Fin n) (Fin n) k) ∘ ρ.rationalMatrix
  have he : IsClosedEmbedding e := Units.isClosedEmbedding_embedProduct.comp
    (ρ.isClosedEmbedding_rationalMatrix hρ)
  refine ⟨_, he.isCompact_preimage (hs.prod (hs.image opHomeomorph.continuous)), fun m => ?_⟩
  change e (x ^ m) ∈ s ×ˢ (opHomeomorph '' s)
  simp only [e, Function.comp_apply, map_zpow]
  exact ⟨h m, _, h (-m), by rw [zpow_neg]; rfl⟩

end Powers

variable {F : Type u} [Field F] [NumberField F]

theorem unipotentBounded : UnipotentBoundedStatement.{u} := by
  intro F _ _
  have hl (v : FinitePlace F) (C : Component (AtPlace F (.inr v))) (x : C.points)
      (hx : C.Unipotent x) : C.IsBoundedPoint x := by
    let : T2Space (AtPlace F (.inr v)) := inferInstanceAs (T2Space (FiniteCompletion F v))
    exact hx.isBoundedPoint _ (isCompact_adicCompletionIntegers F v) (fun n =>
      natCast_mem (v.adicCompletionIntegers F) n)
  constructor
  · intro v C x hx
    let : T2Space (AtPlace F (.inr v)) := inferInstanceAs (T2Space (FiniteCompletion F v))
    exact (hl v C x hx).exists_compact_subgroup
  intro G Z ζ S a V hV v hv
  cases v with
  | inl w => exact (hv (hV w)).elim
  | inr v =>
    let : T2Space (AtPlace F (.inr v)) := inferInstanceAs (T2Space (FiniteCompletion F v))
    let C := (G.localGroup (.inr v)).component ((G.localization (.inr v)).index a.i)
    let f := ((G.localization (.inr v)).component a.i).onPoints
    suffices h : C.IsBoundedPoint (f (a.s⁻¹ * a.x)) from h.exists_compact_subgroup
    rw [map_mul, map_inv]
    by_cases hs : Sum.inr v ∈ S
    · have ha : C.HasSemisimplePart (f a.x) (f a.s) := a.atPlaces ⟨.inr v, hs⟩
      obtain ⟨u, hu, _, he⟩ := ha.2
      rw [he, inv_mul_cancel_left]
      exact hl v C u hu
    · obtain ⟨K, hK, hx⟩ := a.bounded _ hs
      obtain ⟨L, hL, hs'⟩ := a.boundedSS _ hs
      have hcomm : Commute a.s a.x := by
        obtain ⟨u, _, hu, he⟩ := a.jordan.2
        rw [he]
        exact (Commute.refl _).mul_right hu
      exact Component.IsBoundedPoint.mul_of_commute (C := C) (hcomm.map f).inv_left
        ⟨L, hL, fun m => L.zpow_mem (L.inv_mem hs') m⟩ ⟨K, hK, fun m => K.zpow_mem hx m⟩

end Langlands.Stabilization.Geometric
