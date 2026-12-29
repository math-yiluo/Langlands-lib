import Langlands.Endoscopy.Classification.LeviSubdivision
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Convex.Topology
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # The alternating sum of the cells of an open face -/

noncomputable section
namespace Langlands.Endoscopy.LeviSubdivision
open Module
open scoped Classical
universe p q w

namespace Subdivision
variable {d : ℕ}

/-- Empty slices have zero contribution. -/
private def value (L : Submodule ℝ (Space d)) (U : Set (Space d)) : ℂ :=
  if ∃ x ∈ L, x ∈ U then (-1 : ℂ) ^ finrank ℝ L else 0

private theorem wall_rank (L : Submodule ℝ (Space d)) (a : Form d)
    (h : a.comp L.subtype ≠ 0) :
    finrank ℝ (L ⊓ LinearMap.ker a : Submodule ℝ (Space d)) + 1 = finrank ℝ L := by
  have hdim := ((LinearMap.ker (a.comp L.subtype)).equivMapOfInjective L.subtype
    L.subtype_injective).finrank_eq
  have hker : (LinearMap.ker (a.comp L.subtype)).map L.subtype = L ⊓ LinearMap.ker a := by
    rw [LinearMap.ker_comp, Submodule.map_comap_eq, Submodule.range_subtype]
  rw [hker] at hdim
  rw [← hdim]
  exact Module.Dual.finrank_ker_add_one_of_ne_zero h

/-- Cutting an open convex slice into two open sides and the wall preserves its sign. -/
private theorem cut (L : Submodule ℝ (Space d)) (U : Set (Space d))
    (ho : IsOpen U) (hc : Convex ℝ U) (a : Form d) :
    value L (U ∩ {x | a x < 0}) + value L (U ∩ {x | 0 < a x}) +
      value (L ⊓ LinearMap.ker a) U = value L U := by
  let f := a.comp L.subtype
  let S := f '' (L.subtype ⁻¹' U)
  have hneg : (∃ x ∈ L, x ∈ U ∩ {x | a x < 0}) ↔ ∃ y ∈ S, y < 0 := by
    constructor
    · rintro ⟨x, hx, hu, ha⟩
      exact ⟨a x, ⟨⟨x, hx⟩, hu, rfl⟩, ha⟩
    · rintro ⟨_, ⟨x, hu, rfl⟩, ha⟩
      exact ⟨x, x.property, hu, ha⟩
  have hpos : (∃ x ∈ L, x ∈ U ∩ {x | 0 < a x}) ↔ ∃ y ∈ S, 0 < y := by
    constructor
    · rintro ⟨x, hx, hu, ha⟩
      exact ⟨a x, ⟨⟨x, hx⟩, hu, rfl⟩, ha⟩
    · rintro ⟨_, ⟨x, hu, rfl⟩, ha⟩
      exact ⟨x, x.property, hu, ha⟩
  have hzero : (∃ x ∈ (L ⊓ LinearMap.ker a : Submodule ℝ (Space d)), x ∈ U) ↔ 0 ∈ S := by
    constructor
    · rintro ⟨x, ⟨hx, ha⟩, hu⟩
      exact ⟨⟨x, hx⟩, hu, ha⟩
    · rintro ⟨x, hu, ha⟩
      exact ⟨x, ⟨x.property, ha⟩, hu⟩
  have hne : (∃ x ∈ L, x ∈ U) ↔ S.Nonempty := by
    constructor
    · rintro ⟨x, hx, hu⟩
      exact ⟨a x, ⟨x, hx⟩, hu, rfl⟩
    · rintro ⟨_, x, hu, rfl⟩
      exact ⟨x, x.property, hu⟩
  unfold value
  simp only [hneg, hpos, hzero, hne]
  by_cases h : f = 0
  · have hz : ∀ y ∈ S, y = (0 : ℝ) := by
      rintro _ ⟨x, _, rfl⟩
      rw [h, LinearMap.zero_apply]
    have he : S.Nonempty ↔ 0 ∈ S :=
      ⟨by rintro ⟨y, hy⟩; exact hz y hy ▸ hy, fun hy => ⟨0, hy⟩⟩
    have hker : L ⊓ LinearMap.ker a = L := inf_eq_left.mpr (by
      intro x hx
      change f ⟨x, hx⟩ = 0
      rw [h, LinearMap.zero_apply])
    have hn : ¬ ∃ y ∈ S, y < 0 := fun ⟨y, hy, ht⟩ => ht.ne (hz y hy)
    have hp : ¬ ∃ y ∈ S, 0 < y := fun ⟨y, hy, ht⟩ => ht.ne' (hz y hy)
    rw [hker]
    simp only [hn, hp, ite_false, zero_add, he]
  by_cases h0 : (0 : ℝ) ∈ S
  · have hS : IsOpen S := f.isOpenMap_of_finiteDimensional (LinearMap.surjective_of_ne_zero h)
      _ (ho.preimage continuous_subtype_val)
    obtain ⟨u, v, ⟨hu, hv⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hS.mem_nhds h0)
    obtain ⟨m, hm, hm'⟩ := exists_between hu
    obtain ⟨n, hn, hn'⟩ := exists_between hv
    have h₁ : ∃ y ∈ S, y < 0 := ⟨m, hsub ⟨hm, hm'.trans hv⟩, hm'⟩
    have h₂ : ∃ y ∈ S, 0 < y := ⟨n, hsub ⟨hu.trans hn, hn'⟩, hn⟩
    have h₃ : S.Nonempty := ⟨0, h0⟩
    rw [ite_eq_left h₁, ite_eq_left h₂, ite_eq_left h0, ite_eq_left h₃, ← wall_rank L a h, pow_succ]
    ring
  · have hcS : Convex ℝ S := (hc.linear_preimage L.subtype).linear_image f
    have excl (hn : ∃ y ∈ S, y < 0) (hp : ∃ y ∈ S, 0 < y) : False := by
      obtain ⟨x, hx, hx'⟩ := hn
      obtain ⟨y, hy, hy'⟩ := hp
      exact h0 (hcS.ordConnected.out hx hy ⟨hx'.le, hy'.le⟩)
    rw [ite_eq_right h0, add_zero]
    by_cases hn : ∃ y ∈ S, y < 0
    · have he : S.Nonempty := ⟨hn.choose, hn.choose_spec.1⟩
      rw [ite_eq_left hn, ite_eq_right (excl hn), ite_eq_left he, add_zero]
    · have he : S.Nonempty ↔ ∃ y ∈ S, 0 < y := by
        constructor
        · rintro ⟨y, hy⟩
          exact ⟨y, hy, lt_of_le_of_ne (not_lt.mp (fun h => hn ⟨y, hy, h⟩))
            (fun h => h0 (h.symm ▸ hy))⟩
        · rintro ⟨y, hy, _⟩
          exact ⟨y, hy⟩
      simp only [hn, ite_false, zero_add, he]

private theorem same_cons (a : Form d) (as : List (Form d)) (x y : Space d) :
    SameCell (a :: as) x y ↔
      ((a x < 0 ↔ a y < 0) ∧ (0 < a x ↔ 0 < a y)) ∧ SameCell as x y := by
  simp [SameCell]

private theorem sum_split {I : Type*} (s : Finset I) (b : I → ℝ) (f : I → ℂ) :
    ∑ i ∈ s, f i = (∑ i ∈ s with b i < 0, f i) + (∑ i ∈ s with 0 < b i, f i) +
      ∑ i ∈ s with b i = 0, f i := by
  simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rcases lt_trichotomy (b i) 0 with h | h | h
  · simp [h, h.not_gt, h.ne]
  · simp [h]
  · simp [h, h.not_gt, h.ne']

/-- Count a transversal on a possibly empty slice, splitting off one root at a time. -/
private theorem transversal {I : Type*} (point : I → Space d) (roots : List (Form d))
    (s : Finset I) (L : Submodule ℝ (Space d)) (U : Set (Space d))
    (ho : IsOpen U) (hc : Convex ℝ U)
    (hm : ∀ i ∈ s, point i ∈ L ∧ point i ∈ U)
    (hcov : ∀ x ∈ L, x ∈ U → ∃ i ∈ s, SameCell roots x (point i))
    (hu : ∀ i ∈ s, ∀ j ∈ s, SameCell roots (point i) (point j) → i = j) :
    ∑ i ∈ s, (-1 : ℂ) ^ finrank ℝ (cellSpace (point i) L roots) = value L U := by
  induction roots generalizing s L U with
  | nil =>
    unfold value
    split
    · next h =>
        obtain ⟨x, hx, hx'⟩ := h
        obtain ⟨i, hi, _⟩ := hcov x hx hx'
        have he : s = {i} := by
          ext j
          rw [Finset.mem_singleton]
          exact ⟨fun hj => hu j hj i hi (by simp [SameCell]), by rintro rfl; exact hi⟩
        rw [he, Finset.sum_singleton, cellSpace]
    · next h =>
        have he : s = ∅ := Finset.eq_empty_of_forall_notMem (fun i hi =>
          h ⟨point i, hm i hi⟩)
        rw [he, Finset.sum_empty]
  | cons a as ih =>
    have branch (r : ℝ → Prop) [DecidablePred r]
        (L' : Submodule ℝ (Space d)) (U' : Set (Space d))
        (ho' : IsOpen U') (hc' : Convex ℝ U')
        (hreg : ∀ x, x ∈ L' ∧ x ∈ U' ↔ (x ∈ L ∧ x ∈ U) ∧ r (a x))
        (hsign : ∀ x y, r x → (r y ↔ (x < 0 ↔ y < 0) ∧ (0 < x ↔ 0 < y)))
        (hspace : ∀ x, r x → (if x = 0 then L ⊓ LinearMap.ker a else L) = L') :
        ∑ i ∈ s with r (a (point i)), (-1 : ℂ) ^ finrank ℝ (cellSpace (point i) L (a :: as)) =
          value L' U' := by
      let t := s.filter fun i => r (a (point i))
      have ht (i) (hi : i ∈ t) := Finset.mem_filter.mp hi
      refine Eq.trans (b := ∑ i ∈ t, (-1 : ℂ) ^ finrank ℝ (cellSpace (point i) L' as)) ?_
        (ih t L' U' ho' hc' (fun i hi =>
          (hreg _).mpr ⟨hm i (ht i hi).1, (ht i hi).2⟩) ?_ ?_)
      · refine Finset.sum_congr rfl fun i hi => ?_
        rw [cellSpace, hspace _ (ht i hi).2]
      · intro x hx hx'
        obtain ⟨⟨hl, hU⟩, hr⟩ := (hreg x).mp ⟨hx, hx'⟩
        obtain ⟨i, hi, h⟩ := hcov x hl hU
        obtain ⟨h₁, h₂⟩ := (same_cons a as _ _).mp h
        exact ⟨i, Finset.mem_filter.mpr ⟨hi, (hsign _ _ hr).mpr h₁⟩, h₂⟩
      · intro i hi j hj h
        apply hu i (ht i hi).1 j (ht j hj).1
        exact (same_cons a as _ _).mpr ⟨(hsign _ _ (ht i hi).2).mp (ht j hj).2, h⟩
    have ha := a.continuous_of_finiteDimensional
    rw [sum_split s (fun i => a (point i)), ← cut L U ho hc a]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
    · apply branch (· < 0) L _ (ho.inter (isOpen_lt ha continuous_const))
        (hc.inter (convex_halfSpace_lt a.isLinear 0))
      · intro x; simp [and_assoc]
      · intro x y hx; simp [hx, hx.not_gt]; grind
      · intro x hx; simp [hx.ne]
    · apply branch (0 < ·) L _ (ho.inter (isOpen_lt continuous_const ha))
        (hc.inter (convex_halfSpace_gt a.isLinear 0))
      · intro x; simp [and_assoc]
      · intro x y hx; simp [hx, hx.not_gt]; grind
      · intro x hx; simp [hx.ne']
    · apply branch (· = 0) _ U ho hc
      · intro x; simp [and_assoc, and_comm]
      · intro x y hx; simp [hx]; grind
      · intro x hx; simp [hx]

theorem sign_sum {I : Type*} [Fintype I] {rank : I → ℕ} {dimension : ℕ}
    (A : Subdivision I rank dimension) :
    ∑ i, (-1 : ℂ) ^ rank i = (-1 : ℂ) ^ dimension := by
  have h := transversal A.point A.roots Finset.univ A.L A.U A.isOpen A.convex
    (fun i _ => A.mem i) (by simpa using A.covers) (fun i _ j _ => A.unique i j)
  simpa only [value, ite_eq_left A.nonempty, A.dimension_eq, A.rank_eq] using h

end Subdivision

namespace Rows
variable {P : Type p} {Q : Type q} [Fintype P] [Fintype Q] (R : Rows.{p,q,w} P Q)

/-- Regroup by the target parabolic and collect the coefficient of each weight. -/
theorem signs_iff_weighted : R.Signs ↔ R.Weighted := by
  constructor
  · intro hs b
    conv_rhs =>
      enter [2, j]
      rw [← hs j, Finset.sum_mul]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun j i =>
      (-1 : ℂ) ^ R.ambient i *
        ((Finset.univ.filter fun z => R.target i z = j).card : ℂ) * b j)]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_fiberwise Finset.univ (R.target i) (fun z => b (R.target i z)),
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_congr rfl (g := fun _ => b j)
      (fun z hz => congrArg b (Finset.mem_filter.mp hz).2)]
    rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  · intro hw j
    have h := hw (fun k => if k = j then 1 else 0)
    simpa [← Finset.sum_filter] using h

omit [Fintype Q] in
private theorem coefficient (j : Q) :
    ∑ i : P, (-1 : ℂ) ^ R.ambient i *
      ((Finset.univ.filter fun z => R.target i z = j).card : ℂ) =
    ∑ z : R.Fibre j, (-1 : ℂ) ^ R.ambient z.val.1 := by
  let S := Finset.univ.filter fun z : Σ i, R.Weyl i => R.target z.1 z.2 = j
  have hS : ∀ z, z ∈ S ↔ R.target z.1 z.2 = j := by simp [S]
  rw [← Finset.sum_subtype S hS (fun z => (-1 : ℂ) ^ R.ambient z.1)]
  unfold S
  rw [Finset.sum_filter, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

end Rows

theorem leviSign : LeviSignStatement.{p,q,w} := by
  intro P Q _ _ R
  refine ⟨fun hg j => ?_, R.signs_iff_weighted⟩
  rw [R.coefficient j]
  exact (hg j).some.sign_sum

end Langlands.Endoscopy.LeviSubdivision
