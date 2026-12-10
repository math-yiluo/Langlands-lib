import Langlands.BaseChange.CyclicGermTraceSeparation
import Langlands.BaseChange.CyclicSteinbergRotationTrace
import Langlands.BaseChange.UnramifiedSteinbergProductMatching
import Langlands.Combinatorics.FiniteOccurrenceMatching
import Langlands.Representation.Parabolic.FlattenedProductInduction

/-! # Reordering products of centered cyclic Steinberg factors by partitions -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open GeneralLinear Geometric Unramified BushnellKutzko.SplitTypeJacquet
open CyclicSteinbergRotationTrace CyclicSteinbergColumnTrace RotationCosetTables

universe u v

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup

set_option hygiene false in
local notation "T" => F.canonicalTopologicalData

set_option allowUnsafeReducibility true in
attribute [local reducible] scaleShape

private abbrev cyclicRows {N r : ℕ} (C : BlockShape N) (d : Fin C.length → ℕ)
    (hC : ∀ i, C.size i = r * (d i + 1)) : BlockRefinement C :=
  fun i => (BlockShape.uniform r (d i + 1) (Nat.succ_pos (d i))).rankCast (hC i).symm

private abbrev cyclicRowParameter {N : ℕ} (C : BlockShape N) (S : BlockRefinement C)
    (ζ : ℂˣ) (j : Fin (C.flatten S).length) : ℂˣ :=
  ζ ^ ((C.flattenBlockEquiv S).symm j).2.val

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 650000 in
private def uniformCyclicInducedEquiv {N d r : ℕ} (h : N = r * (d + 1))
    (hr : 0 < r) (ζ : ℂˣ) :
    let B := (BlockShape.uniform r (d + 1) (Nat.succ_pos d)).rankCast h.symm
    ((T).normalizedProductInduced B (fun j =>
      (unramifiedSteinbergFactor.{u,v} F (ζ ^ j.val) (B.size j) (B.positive j)).representation)).Equiv
      (centeredSteinbergProduct.{u,v} F h (Nat.succ_pos d) hr ζ) := by
  cases N with
  | zero => exact (Nat.not_lt_zero 0 (h.symm ▸ Nat.mul_pos hr (Nat.succ_pos d))).elim
  | succ m =>
    let B := CyclicPrincipalSeriesRowFactorization.rowShape h
    change ((T).normalizedProductInduced B (fun j =>
      (unramifiedSteinbergFactor.{u,v} F (ζ ^ j.val) (B.size j) (B.positive j)).representation)).Equiv
      (inducedSteinberg.{u,v} F h ζ)
    exact (T).normalizedProductInducedEquiv B (fun _ => Representation.Equiv.refl _)

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 850000 in
private def cyclicProductFlattenEquiv {N r : ℕ} (hr : 0 < r) (C : BlockShape N)
    (d : Fin C.length → ℕ) (hC : ∀ i, C.size i = r * (d i + 1)) (ζ : ℂˣ) :
    let S := cyclicRows C d hC
    (unramifiedSteinbergProduct.{u,v} F (C.flatten S) (cyclicRowParameter C S ζ)).representation.Equiv
      ((T).normalizedProductInduced C (fun i =>
        centeredSteinbergProduct.{u,v} F (hC i) (Nat.succ_pos (d i)) hr ζ)) := by
  intro S
  let factors (i : Fin C.length) (j : Fin (S i).length) :=
    unramifiedSteinbergFactor.{u,v} F (ζ ^ j.val) ((S i).size j) ((S i).positive j)
  let flat := Parabolic.flattenedSmoothFamily F T C S factors
  let flatSteinberg (j : Fin (C.flatten S).length) :=
    unramifiedSteinbergFactor.{u,v} F (cyclicRowParameter C S ζ j)
      ((C.flatten S).size j) ((C.flatten S).positive j)
  let compare : ((T).normalizedProductInduced (C.flatten S) (fun j => (flatSteinberg j).representation)).Equiv
      ((T).normalizedProductInduced (C.flatten S) (fun j => (flat j).representation)) :=
    (T).normalizedProductInducedEquiv (C.flatten S) (fun _ => Representation.Equiv.refl _)
  refine ((T).normalizedProductInductionObjEquiv (C.flatten S) flatSteinberg).trans (compare.trans ?_)
  refine (Parabolic.flattenedProductInducedEquiv F T C S factors).trans ?_
  exact (T).normalizedProductInducedEquiv C (fun i => uniformCyclicInducedEquiv F (hC i) hr ζ)

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 900000 in
private theorem cyclicProduct_equiv_of_reindex {N r : ℕ} (hN : 0 < N) (hr : 0 < r)
    (C D : BlockShape N) (d : Fin C.length → ℕ) (e : Fin D.length → ℕ)
    (hC : ∀ i, C.size i = r * (d i + 1)) (hD : ∀ i, D.size i = r * (e i + 1))
    (ζ : ℂˣ) (hζ : ‖(ζ : ℂ)‖ = 1) (f : Fin C.length ≃ Fin D.length)
    (hf : ∀ i, d i + 1 = e (f i) + 1) :
    Nonempty (((T).normalizedProductInduced C (fun i =>
      centeredSteinbergProduct.{u,v} F (hC i) (Nat.succ_pos (d i)) hr ζ)).Equiv
        ((T).normalizedProductInduced D (fun i =>
          centeredSteinbergProduct.{u,v} F (hD i) (Nat.succ_pos (e i)) hr ζ))) := by
  let S := cyclicRows C d hC
  let U := cyclicRows D e hD
  let g : (Σ _ : Fin C.length, Fin r) ≃ (Σ _ : Fin D.length, Fin r) :=
    Equiv.sigmaCongr f (fun _ => Equiv.refl _)
  let gflat := (C.flattenBlockEquiv S).symm.trans (g.trans (D.flattenBlockEquiv U))
  have hsize (j : Fin (C.flatten S).length) :
      (C.flatten S).size j = (D.flatten U).size (gflat j) := by
    obtain ⟨q, rfl⟩ := (C.flattenBlockEquiv S).surjective j
    change (C.flatten S).size (C.flattenBlockEquiv S q) =
      (D.flatten U).size (D.flattenBlockEquiv U (g ((C.flattenBlockEquiv S).symm
        (C.flattenBlockEquiv S q))))
    rw [Equiv.symm_apply_apply, C.flatten_size_flattenBlockEquiv, D.flatten_size_flattenBlockEquiv]
    exact hf q.1
  have hparam (j : Fin (C.flatten S).length) :
      cyclicRowParameter C S ζ j = cyclicRowParameter D U ζ (gflat j) := by
    let q := (C.flattenBlockEquiv S).symm j
    change ζ ^ q.2.val = ζ ^ ((D.flattenBlockEquiv U).symm
      (D.flattenBlockEquiv U (g q))).2.val
    rw [Equiv.symm_apply_apply]
    rfl
  have hunit (k : ℕ) : ‖((ζ ^ k : ℂˣ) : ℂ)‖ = 1 := by
    rw [Units.val_pow_eq_pow_val, norm_pow, hζ, one_pow]
  obtain ⟨iso⟩ := (unramifiedSteinbergProduct_iso_iff.{u,v} F hN (C.flatten S) (D.flatten U)
    (cyclicRowParameter C S ζ) (cyclicRowParameter D U ζ) (fun _ => hunit _) (fun _ => hunit _)).mpr
      ⟨gflat, hsize, hparam⟩
  exact ⟨(cyclicProductFlattenEquiv F hr C d hC ζ).symm.trans
    ((SmoothRep.equivOfIso iso).trans (cyclicProductFlattenEquiv F hr D e hD ζ))⟩

/-- If all coarse blocks have ranks divisible by `r * b`, their centered
cyclic induction is equivalent to the product for one partition at denominator `b`. -/
def CyclicSteinbergPartitionReorderingStatement : Prop :=
  ∀ {m s r b : ℕ} (hN : b * (r * s) = m + 1) (hr : 0 < r) (hb : 0 < b)
    (C : BlockShape (m + 1)) (d : Fin C.length → ℕ)
    (hC : ∀ i, C.size i = r * (d i + 1)), (∀ i, r * b ∣ C.size i) →
    ∀ ζ : ℂˣ, ‖(ζ : ℂ)‖ = 1 →
      ∃ β : s.Partition, Nonempty (((T).normalizedProductInduced C (fun i =>
        centeredSteinbergProduct.{u,v} F (hC i) (Nat.succ_pos (d i)) hr ζ)).Equiv
        (partitionSteinbergProduct.{u,v} F (partitionBlockShape β) hN hr hb ζ))

private def centeredProduct_equiv_of_size_eq {N n n' r : ℕ} (h : n = n')
    (hN : N = r * n) (hN' : N = r * n') (hn : 0 < n) (hn' : 0 < n') (hr : 0 < r) (ζ : ℂˣ) :
    (centeredSteinbergProduct.{u,v} F hN hn hr ζ).Equiv
      (centeredSteinbergProduct.{u,v} F hN' hn' hr ζ) := by
  subst n'
  exact Representation.Equiv.refl _

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 1100000 in
theorem cyclicSteinbergPartitionReordering : CyclicSteinbergPartitionReorderingStatement.{u,v} F := by
  intro m s r b hN hr hb C d hC hdiv ζ hζ
  let size (i : Fin C.length) := (d i + 1) / b
  have hsize (i : Fin C.length) : b * size i = d i + 1 := by
    obtain ⟨j, hj⟩ := hdiv i
    have hdvd : b ∣ d i + 1 := by
      refine ⟨j, Nat.eq_of_mul_eq_mul_left hr ?_⟩
      rw [← hC i, ← mul_assoc, hj]
    exact Nat.mul_div_cancel' hdvd
  have hpos (i : Fin C.length) : 0 < size i := by
    by_contra! h
    simpa [Nat.eq_zero_of_le_zero h] using hsize i
  have hsum : ∑ i, size i = s := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hr hb)
    rw [Finset.mul_sum]
    calc
      ∑ i, r * b * size i = ∑ i, C.size i := by
        exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc, hsize, hC]
      _ = r * b * s := by rw [C.sum_eq, ← hN]; ac_rfl
  let β : s.Partition := {
    parts := List.ofFn size
    parts_pos := by
      intro k hk
      change k ∈ List.ofFn size at hk
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hk
      exact hpos i
    parts_sum := by
      rw [Multiset.sum_coe, List.sum_ofFn, hsum] }
  have hsort : (List.ofFn size : Multiset ℕ) = List.ofFn (partitionColumnSizes β) := by
    change β.parts = (List.ofFn β.parts.sort.get : Multiset ℕ)
    rw [List.ofFn_get, Multiset.sort_eq]
  obtain ⟨f, hf⟩ := Combinatorics.exists_equiv_of_ofFn_multiset_eq
    size (partitionColumnSizes β) hsort
  let B := partitionBlockShape β
  let D := scaleShape (scaleShape B r (r * s) rfl hr) b (m + 1) hN hb
  let e (i : Fin D.length) := b * B.size i - 1
  have he (i : Fin D.length) : e i + 1 = b * B.size i :=
    Nat.sub_add_cancel (Nat.mul_pos hb (B.positive i))
  have hD (i : Fin D.length) : D.size i = r * (e i + 1) := by
    change b * (r * B.size i) = r * (e i + 1)
    rw [he, Nat.mul_left_comm]
  obtain ⟨a⟩ := cyclicProduct_equiv_of_reindex.{u,v} F (Nat.succ_pos m) hr C D d e hC hD
    ζ hζ f (fun i => ((hsize i).symm.trans
      (congrArg (fun k : ℕ => b * k) (hf i))).trans (he (f i)).symm)
  refine ⟨β, ⟨a.trans ?_⟩⟩
  change ((T).normalizedProductInduced D (fun i =>
    centeredSteinbergProduct.{u,v} F (hD i) (Nat.succ_pos (e i)) hr ζ)).Equiv
      ((T).normalizedProductInduced D (fun i => blockSteinbergProduct.{u,v} F B hb hr ζ i))
  exact (T).normalizedProductInducedEquiv D (fun i =>
    centeredProduct_equiv_of_size_eq F (he i) (hD i) (Nat.mul_left_comm b r _)
      (Nat.succ_pos (e i)) (Nat.mul_pos hb (B.positive i)) hr ζ)

end Langlands.BaseChange
