import Langlands.Covering.BrylinskiDeligne.HigherRankSteinbergOrderedProducts
import Mathlib.LinearAlgebra.RootSystem.Finite.Lemmas

/-! # Root geometry for the universality of the Steinberg presentation

Facts about the roots of a reduced crystallographic root datum used in Steinberg's proof of
universality (Lectures, Chapter 7, Theorem 10): pairing bounds, heights vanishing on one root
and positive on another, a non-orthogonal neighbor of every root of an indecomposable system
of rank at least two, the type `B₂` configuration attached to a root with no pairing `±1`, and
Weyl conjugation by the Weyl word of an arbitrary root in the torus-defect quotient. -/

noncomputable section

universe u

namespace Langlands.Covering.BrylinskiDeligne.HigherRankSteinberg

open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence

variable {J X Y : Type u} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum J X Y}

local notation "opp" => negIndex P

section Pairings

theorem pairing_opp_right (i j : J) : P.pairing i (opp j) = -P.pairing i j := by
  rw [negIndex_apply, RootPairing.pairing_reflectionPerm_self_right]

theorem pairing_opp_left (i j : J) : P.pairing (opp i) j = -P.pairing i j := by
  rw [negIndex_apply, RootPairing.pairing_reflectionPerm_self_left]

theorem pairing_reflect_reflect (i j l : J) :
    P.pairing (P.reflectionPerm i j) (P.reflectionPerm i l) = P.pairing j l := by
  rw [RootPairing.pairing_reflectionPerm, RootPairing.reflectionPerm_self]

/-- The pairing of a root with a coroot, computed from an expression of the root. -/
theorem pairing_of_root_eq {r : J} {z : X} (hr : P.root r = z) (j : J) :
    P.pairing r j = P.toLinearMap z (P.coroot j) := by
  rw [← hr, RootPairing.root_coroot_eq_pairing]

theorem pairing_reflectionPerm_left (i j l : J) :
    P.pairing (P.reflectionPerm i j) l = P.pairing j l - P.pairing j i * P.pairing i l := by
  rw [pairing_of_root_eq (RootPairing.root_reflectionPerm P i j), RootPairing.reflection_apply_root]
  simp only [map_sub, map_zsmul, LinearMap.sub_apply, LinearMap.smul_apply,
    RootPairing.root_coroot_eq_pairing, smul_eq_mul]

/-- Reflection in a root not orthogonal to `i` moves `i`. -/
theorem reflectionPerm_ne_self {i γ : J} (hp : P.pairing i γ ≠ 0) : P.reflectionPerm γ i ≠ i := by
  intro he
  have h := pairing_reflectionPerm_left (P := P) γ i γ
  rw [he, RootPairing.pairing_same] at h
  apply hp
  linarith

/-- Reflection in `γ` preserves the roots different from `±γ`. -/
theorem reflectionPerm_ne_axis {γ r : J} (hr : r ≠ γ) (hro : r ≠ opp γ) :
    P.reflectionPerm γ r ≠ γ ∧ P.reflectionPerm γ r ≠ opp γ := by
  constructor
  · intro he
    apply hro
    rw [← P.reflectionPerm_self γ r, he, negIndex_apply]
  · intro he
    apply hr
    rw [← P.reflectionPerm_self γ r, he, negIndex_apply, P.reflectionPerm_self]

theorem reflectionPerm_reflectionPerm' (i j : J) :
    P.reflectionPerm (P.reflectionPerm i j) =
      P.reflectionPerm i * P.reflectionPerm j * P.reflectionPerm i := by
  ext l
  apply P.root.injective
  simp only [Equiv.Perm.mul_apply, RootPairing.root_reflectionPerm,
    RootPairing.reflection_reflectionPerm]
  rfl

variable [Finite J] [P.IsReduced]

omit [Finite J] [P.IsReduced] in
theorem pairingIn_eq_pairing (i j : J) : P.pairingIn ℤ i j = P.pairing i j := by
  rw [← P.algebraMap_pairingIn ℤ, Algebra.algebraMap_self, RingHom.id_apply]

/-- The possible pairs of pairings of two roots of a reduced root datum. -/
theorem pairing_pair_mem (i j : J) :
    (P.pairing i j, P.pairing j i) ∈ ({(0, 0), (1, 1), (-1, -1), (1, 2), (2, 1), (-1, -2),
      (-2, -1), (1, 3), (3, 1), (-1, -3), (-3, -1), (2, 2), (-2, -2)} : Set (ℤ × ℤ)) := by
  have h := P.pairingIn_pairingIn_mem_set_of_isCrystal_of_isRed i j
  rwa [pairingIn_eq_pairing, pairingIn_eq_pairing] at h

/-- The possible pairs of pairings of two roots that are neither equal nor opposite. -/
theorem pairing_pair_mem_of_ne {i j : J} (hji : j ≠ i) (hj : j ≠ opp i) :
    (P.pairing i j, P.pairing j i) ∈ ({(0, 0), (1, 1), (-1, -1), (1, 2), (2, 1), (-1, -2),
      (-2, -1), (1, 3), (3, 1), (-1, -3), (-3, -1)} : Set (ℤ × ℤ)) := by
  have h := P.pairingIn_pairingIn_mem_set_of_isCrystal_of_isRed' (i := i) (j := j)
    (fun he => hji (P.root.injective he).symm)
    (fun he => (root_ne_neg_root_of_ne_negIndex hj) (by rw [he]))
  rwa [pairingIn_eq_pairing, pairingIn_eq_pairing] at h

theorem pairing_bound (i j : J) : -3 ≤ P.pairing i j ∧ P.pairing i j ≤ 3 := by
  have h := pairing_pair_mem (P := P) i j
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h
  omega

/-- The coxeter weight of two roots that are neither equal nor opposite is at most three. -/
theorem pairing_mul_le_three {i j : J} (hji : j ≠ i) (hj : j ≠ opp i) :
    0 ≤ P.pairing i j * P.pairing j i ∧ P.pairing i j * P.pairing j i ≤ 3 ∧
      (P.pairing i j = 0 ↔ P.pairing j i = 0) := by
  have h := pairing_pair_mem_of_ne (P := P) hji hj
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h <;> rw [h.1, h.2] <;> norm_num


/-- Reflection in a root `γ` that is neither equal nor opposite to `i` does not send `i` to its
opposite. -/
theorem reflectionPerm_ne_opp_self {i γ : J} (hγi : γ ≠ i) (hγo : γ ≠ opp i) :
    P.reflectionPerm γ i ≠ opp i := by
  intro he
  have h := pairing_reflectionPerm_left (P := P) γ i i
  rw [he, pairing_opp_left, RootPairing.pairing_same] at h
  have hb := pairing_mul_le_three (P := P) hγi hγo
  linarith [hb.2.1]

/-- Reflection in a non-orthogonal neighbor `γ` of `i` moves `i` and its opposite off the pair
`{i, -i}`. -/
theorem reflectionPerm_ne_pair {i γ : J} (hγi : γ ≠ i) (hγo : γ ≠ opp i) (hp : P.pairing i γ ≠ 0)
    {r : J} (hr : r = i ∨ r = opp i) :
    P.reflectionPerm γ r ≠ i ∧ P.reflectionPerm γ r ≠ opp i := by
  have h1 := reflectionPerm_ne_self (P := P) hp
  have h2 := reflectionPerm_ne_opp_self (P := P) hγi hγo
  rcases hr with rfl | rfl
  · exact ⟨h1, h2⟩
  · rw [reflect_opp]
    refine ⟨fun he => h2 ?_, fun he => h1 ?_⟩
    · rw [← negIndex_negIndex P (P.reflectionPerm γ i), he]
    · rw [← negIndex_negIndex P (P.reflectionPerm γ i), he, negIndex_negIndex]

end Pairings

section Heights

/-- The integral height killing the first root and positive on the second one. It has the
defining expression of the separating height of `HigherRankSteinbergWeyl`. -/
def axisHeight (i j : J) : X →+ ℤ :=
  (2 : ℤ) • (P.toLinearMap.flip (P.coroot j)).toAddMonoidHom -
    P.pairing i j • (P.toLinearMap.flip (P.coroot i)).toAddMonoidHom

/-- The evaluation formula of `axisHeight`, which is `separatingHeight_apply`. -/
theorem axisHeight_apply (i j : J) (z : X) :
    axisHeight (P := P) i j z = 2 * P.toLinearMap z (P.coroot j) -
      P.pairing i j * P.toLinearMap z (P.coroot i) :=
  separatingHeight_apply (P := P) i j z

theorem axisHeight_root_left (i j : J) : axisHeight (P := P) i j (P.root i) = 0 := by
  rw [axisHeight_apply, RootPairing.root_coroot_eq_pairing, RootPairing.root_coroot_eq_pairing,
    RootPairing.pairing_same]
  ring

theorem height_reflect {height : X →+ ℤ} {i : J} (hi : height (P.root i) = 0) (j : J) :
    height (P.root (P.reflectionPerm i j)) = height (P.root j) := by
  rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_root, map_sub, map_zsmul,
    hi, smul_zero, sub_zero]

variable [Finite J] [P.IsReduced]

theorem axisHeight_pos {i j : J} (hji : j ≠ i) (hj : j ≠ opp i) :
    0 < axisHeight (P := P) i j (P.root j) := by
  have h := pairing_mul_le_three (P := P) hji hj
  rw [axisHeight_apply, RootPairing.root_coroot_eq_pairing, RootPairing.root_coroot_eq_pairing,
    RootPairing.pairing_same]
  nlinarith [h.2.1]

/-- A height vanishing on one root and positive on another that is neither equal nor
opposite to it. -/
theorem exists_height_zero_pos {i j : J} (hji : j ≠ i) (hj : j ≠ opp i) :
    ∃ θ : X →+ ℤ, θ (P.root i) = 0 ∧ 0 < θ (P.root j) :=
  ⟨axisHeight i j, axisHeight_root_left i j, axisHeight_pos hji hj⟩

/-- A height positive on two roots that are not opposite. -/
theorem exists_height_pos_pos {i j : J} (hj : j ≠ opp i) :
    ∃ θ : X →+ ℤ, 0 < θ (P.root i) ∧ 0 < θ (P.root j) := by
  let c : X →+ ℤ := (P.toLinearMap.flip (P.coroot i)).toAddMonoidHom
  have hc (z : X) : c z = P.toLinearMap z (P.coroot i) := rfl
  by_cases hji : j = i
  · subst j
    refine ⟨c, ?_, ?_⟩ <;>
    · rw [hc, RootPairing.root_coroot_eq_pairing, RootPairing.pairing_same]
      norm_num
  · obtain ⟨θ, hθi, hθj⟩ := exists_height_zero_pos (P := P) hji hj
    refine ⟨(4 : ℤ) • θ + c, ?_, ?_⟩
    · simp only [AddMonoidHom.add_apply, AddMonoidHom.smul_apply, hθi, smul_zero, zero_add, hc,
        RootPairing.root_coroot_eq_pairing, RootPairing.pairing_same]
      norm_num
    · simp only [AddMonoidHom.add_apply, AddMonoidHom.smul_apply, hc,
        RootPairing.root_coroot_eq_pairing, smul_eq_mul]
      have := (pairing_bound (P := P) j i).1
      omega

end Heights

section Neighbors

variable {b : P.Base}

theorem simple_ne_opp_simple' (i j : b.support) : (i : J) ≠ opp (j : J) := by
  intro he
  have hpos : b.IsPos (opp (j : J)) := by
    rw [← he]
    exact b.isPos_of_mem_support i.property
  exact (RootPairing.Base.IsPos.neg_iff_not b (j : J)).mp hpos (b.isPos_of_mem_support j.property)

theorem pairing_wordPerm (l : List b.support) (i j : J) :
    P.pairing (wordPerm l i) (wordPerm l j) = P.pairing i j := by
  induction l with
  | nil => rfl
  | cons r l ih => simp only [wordPerm_cons, Equiv.Perm.mul_apply, pairing_reflect_reflect, ih]

theorem wordPerm_conj (l : List b.support) (i : J) :
    wordPerm l * P.reflectionPerm i * (wordPerm l)⁻¹ = P.reflectionPerm (wordPerm l i) := by
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [wordPerm_cons, Equiv.Perm.mul_apply, reflectionPerm_reflectionPerm', ← ih, mul_inv_rev,
      RootPairing.reflectionPerm_inv]
    group

variable [Finite J] [P.IsReduced]

omit [P.IsReduced] in
theorem exists_simple_neighbor (hconn : b.cartanMatrix.IsIndecomposable) [Nontrivial b.support]
    (i : b.support) : ∃ j₀ : b.support, j₀ ≠ i ∧ P.pairing i j₀ ≠ 0 := by
  classical
  by_contra h
  have hz (j : b.support) (hj : j ≠ i) : P.pairing i j = 0 := by
    by_contra hne
    exact h ⟨j, hj, hne⟩
  let block : b.support → ℕ := fun j => if j = i then 1 else 0
  have ht : b.cartanMatrix.BlockTriangular block := by
    intro j r hlt
    by_cases hj : j = i
    · subst j
      have hr : r ≠ i := by
        intro e
        subst r
        exact lt_irrefl _ hlt
      exact b.cartanMatrix_apply_eq_zero_iff_pairing.mpr (hz r hr)
    · have hzero : block j = 0 := ite_eq_right hj
      rw [hzero] at hlt
      omega
  obtain ⟨n, hn⟩ :=
    (Matrix.isIndecomposable_iff_blockTriangular_const b.cartanMatrix).mp hconn block ht
  obtain ⟨j, hj⟩ := exists_ne i
  have hi' : block i = n := congrFun hn i
  have hj' : block j = n := congrFun hn j
  have h1 : block i = 1 := ite_eq_left rfl
  have h0 : block j = 0 := ite_eq_right hj
  omega

/-- In an indecomposable root system of rank at least two every root has a non-orthogonal
root that is neither equal nor opposite to it. -/
theorem exists_neighbor_root (hconn : b.cartanMatrix.IsIndecomposable) [Nontrivial b.support]
    (α : J) : ∃ γ : J, γ ≠ α ∧ γ ≠ opp α ∧ P.pairing α γ ≠ 0 := by
  obtain ⟨l, i, rfl⟩ := exists_wordPerm_simple (b := b) α
  obtain ⟨j, hji, hp⟩ := exists_simple_neighbor hconn i
  refine ⟨wordPerm l j, fun he => hji (Subtype.ext ((wordPerm l).injective he)), fun he => ?_, ?_⟩
  · rw [← wordPerm_opp] at he
    exact simple_ne_opp_simple' j i ((wordPerm l).injective he)
  · rw [pairing_wordPerm]; exact hp

/-- A root with no pairing `±1` with any root is long in a `B₂` configuration: some root `a`
satisfies `⟨α, a^∨⟩ = 2` and `⟨a, α^∨⟩ = 1`. -/
theorem exists_b2_partner (hconn : b.cartanMatrix.IsIndecomposable) [Nontrivial b.support]
    {α : J} (hbad : ∀ γ, P.pairing α γ ≠ 1 ∧ P.pairing α γ ≠ -1) :
    ∃ a : J, P.pairing α a = 2 ∧ P.pairing a α = 1 := by
  obtain ⟨γ, hγα, hγo, hp⟩ := exists_neighbor_root hconn α
  have h := pairing_pair_mem_of_ne (P := P) hγα hγo
  have h1 := hbad γ
  have hs : P.pairing α (P.reflectionPerm γ α) = 2 - P.pairing α γ * P.pairing γ α := by
    rw [RootPairing.pairing_reflectionPerm, pairing_of_root_eq (RootPairing.root_reflectionPerm
      P γ α), RootPairing.reflection_apply_root]
    simp only [map_sub, map_zsmul, LinearMap.sub_apply, LinearMap.smul_apply,
      RootPairing.root_coroot_eq_pairing, RootPairing.pairing_same, smul_eq_mul]
  have h3 := hbad (P.reflectionPerm γ α)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h
  · exact (hp h.1).elim
  · exact (h1.1 h.1).elim
  · exact (h1.2 h.1).elim
  · exact (h1.1 h.1).elim
  · exact ⟨γ, h.1, h.2⟩
  · exact (h1.2 h.1).elim
  · refine ⟨opp γ, ?_, ?_⟩
    · rw [pairing_opp_right, h.1]; norm_num
    · rw [pairing_opp_left, h.2]; norm_num
  · exact (h1.1 h.1).elim
  · rw [h.1, h.2] at hs; exact (h3.2 (by rw [hs]; norm_num)).elim
  · exact (h1.2 h.1).elim
  · rw [h.1, h.2] at hs; exact (h3.2 (by rw [hs]; norm_num)).elim

end Neighbors

section Weyl

variable {b : P.Base} [Finite J] [P.IsReduced] (D : ChevalleyLieData P b) {k : Type u} [Field k]
  (M : D.toChevalleyData.ChevGroup k) (hconn : b.cartanMatrix.IsIndecomposable)
  [Nontrivial b.support] [Module.Finite ℤ X] [Module.Free ℤ X]

include M hconn

/-- The Weyl word of any root permutes the root lines by the corresponding reflection. -/
theorem weyl_conjugatesRoots (γ : J) (a : kˣ) :
    ConjugatesRoots D (w D γ a) (P.reflectionPerm γ) := by
  obtain ⟨l, i, rfl⟩ := exists_wordPerm_simple (b := b) γ
  obtain ⟨c, hc⟩ := liftWord_conj_w D M hconn l i (1 : kˣ)
  rw [mul_one] at hc
  have hw : w D (wordPerm l i) a =
      h D (wordPerm l i) a * (h D (wordPerm l i) c)⁻¹ *
        (liftWord D l * w D i 1 * (liftWord D l)⁻¹) := by
    rw [hc, w_eq_h_mul D _ c, w_eq_h_mul D _ a]
    group
  rw [hw]
  have hword := liftWord_conjugatesRoots D M hconn l
  have hconj := ((torusWord_conjugatesRoots D M hconn (wordPerm l (i : J)) a).mul D
    ((torusWord_conjugatesRoots D M hconn (wordPerm l (i : J)) c).inv D)).mul D
    ((hword.mul D (simpleWeyl_conjugatesRoots D M hconn i 1)).mul D (hword.inv D))
  rwa [inv_one, one_mul, one_mul, wordPerm_conj] at hconj

end Weyl

end Langlands.Covering.BrylinskiDeligne.HigherRankSteinberg
