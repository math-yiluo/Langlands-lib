import Langlands.Endoscopy.Weighted.PairedInterval
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! # The relative lattice index for a transverse coroot -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard Multiplicative AddSubgroup

variable {ι : Type*} [PartialOrder ι] [OrderBot ι] {X Y V : Type*}
  [AddCommGroup X] [AddCommGroup Y] [AddCommGroup V]

namespace CenterPresentation
variable (P : CenterPresentation ι X V)

/-- Characters of the base center killed by the additional relation `x`. -/
def rootKernel (x : X) : Subgroup (TorusPoints X) :=
  latticeAnnihilator (P.relations ⊥ ⊔ zmultiples x)

theorem mem_rootKernel (x : X) (χ : TorusPoints X) :
    χ ∈ P.rootKernel x ↔ χ ∈ P.center ⊥ ∧ χ (ofAdd x) = 1 := by
  constructor
  · intro h
    exact ⟨fun t ht => h t (show t.toAdd ∈ P.relations ⊥ ⊔ zmultiples x from mem_sup_left ht),
      h (ofAdd x) (show x ∈ P.relations ⊥ ⊔ zmultiples x from mem_sup_right (mem_zmultiples x))⟩
  · rintro ⟨hc, hx⟩ t ht
    obtain ⟨a, ha, b, hb, hab⟩ := mem_sup.mp (show t.toAdd ∈ P.relations ⊥ ⊔ zmultiples x from ht)
    obtain ⟨n, rfl⟩ := mem_zmultiples_iff.mp hb
    have ht' : ofAdd a * ofAdd (n • x) = t := congrArg ofAdd hab
    rw [← ht', map_mul, hc (ofAdd a) ha, one_mul, ofAdd_zsmul, map_zpow, hx, one_zpow]

/-- Order of the kernel on the base center modulo the larger Levi center,
using the relative-index convention. -/
def rootIndex (L : ι) (x : X) : ℕ := (P.center L).relIndex (P.rootKernel x)

theorem rootIndex_eq [Module.Free ℤ X] [Module.Finite ℤ X] {L : ι} {x : X}
    (hx : x ∈ P.relations L) (hf : (zmultiples (P.q x)).IsFiniteRelIndex (P.lattice L)) :
    P.rootIndex L x = (zmultiples (P.q x)).relIndex (P.lattice L) := by
  let S := P.relations ⊥ ⊔ zmultiples x
  have hS : S ≤ P.relations L := sup_le (P.mono bot_le) (zmultiples_le.mpr hx)
  have hk : P.q.ker ⊓ P.relations L ≤ S := (P.faithful L).trans le_sup_left
  have hmap : S.map P.q = zmultiples (P.q x) := by
    change (P.relations ⊥ ⊔ zmultiples x).map P.q = _
    rw [AddSubgroup.map_sup, P.q.map_zmultiples]
    change P.lattice ⊥ ⊔ _ = _
    rw [P.lattice_bot, bot_sup_eq]
  have hr : (zmultiples (P.q x)).relIndex (P.lattice L) = S.relIndex (P.relations L) := by
    rw [← hmap, lattice, ← AddSubgroup.relIndex_comap, AddSubgroup.comap_map_eq,
      ← AddSubgroup.inf_relIndex_right, sup_inf_assoc_of_le _ hS, sup_eq_left.mpr hk]
  obtain ⟨_, _, _, he, hc⟩ := annihilatorQuotient X S (P.relations L) hS
    ⟨hr ▸ hf.relIndex_ne_zero⟩
  rw [hr]
  exact he.trans hc

end CenterPresentation

namespace Transverse
variable [Module ℚ V]

private theorem scale_index {A : AddSubgroup V} {x : V} (hx : x ∈ A) (hx0 : x ≠ 0) (m : ℕ) :
    (zmultiples (m • x)).relIndex A = m * (zmultiples x).relIndex A := by
  have hle : zmultiples (m • x) ≤ zmultiples x :=
    zmultiples_le.mpr ((zmultiples x).nsmul_mem (mem_zmultiples x) m)
  rw [← AddSubgroup.relIndex_mul_relIndex _ _ _ hle (zmultiples_le.mpr hx)]
  have hz : addOrderOf x = 0 := by
    apply addOrderOf_eq_zero_iff'.mpr
    intro n hn
    rw [← Nat.cast_smul_eq_nsmul ℚ]
    exact smul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') hx0
  have hi := AddSubgroup.relIndex_zmultiples_zsmul x (m : ℤ)
  simp only [natCast_zsmul, hz, Nat.cast_zero, Int.gcd_zero_right, Int.natAbs_natCast] at hi
  rw [hi]

/-- Compute the relative index with the common cyclic sublattice generated
by either of the two cleared coroots. -/
theorem relative_index {A B : AddSubgroup V} (hc : B.Commensurable A)
    {x y : V} (hx : x ∈ A) (hy : y ∈ B) (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hf : (zmultiples x).IsFiniteRelIndex A) (hg : (zmultiples y).IsFiniteRelIndex B)
    {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hs : m • x = n • y) :
    relativeIndex B A = ((n : ℚ) * (zmultiples y).relIndex B) /
      ((m : ℚ) * (zmultiples x).relIndex A) := by
  let K := zmultiples (m • x)
  have ha : K.relIndex A = m * (zmultiples x).relIndex A := scale_index hx hx0 m
  have hb : K.relIndex B = n * (zmultiples y).relIndex B := by
    unfold K
    rw [hs, scale_index hy hy0]
  rw [(relativeIndex_formula V B A hc).2 K
    (zmultiples_le.mpr (hs.symm ▸ B.nsmul_mem hy n)) (zmultiples_le.mpr (A.nsmul_mem hx m))
    ⟨by rw [hb]; exact mul_ne_zero hn hg.relIndex_ne_zero⟩
    ⟨by rw [ha]; exact mul_ne_zero hm hf.relIndex_ne_zero⟩, hb, ha, Nat.cast_mul, Nat.cast_mul]

end Transverse

namespace CenterPresentation
variable [Module ℚ V] [Module.Free ℤ X] [Module.Finite ℤ X]
  [Module.Free ℤ Y] [Module.Finite ℤ Y] (P : CenterPresentation ι X V)
  (Q : CenterPresentation ι Y V) {L : ι} {x : X} {y : Y}

/-- A pair of relations spanning finite-index cyclic subgroups in the
respective lattices, with matching positive integral multiples. -/
structure RankOne (L : ι) (x : X) (y : Y) (m n : ℕ) : Prop where
  left : x ∈ P.relations L
  right : y ∈ Q.relations L
  ne_left : P.q x ≠ 0
  ne_right : Q.q y ≠ 0
  finite_left : (zmultiples (P.q x)).IsFiniteRelIndex (P.lattice L)
  finite_right : (zmultiples (Q.q y)).IsFiniteRelIndex (Q.lattice L)
  m_ne : m ≠ 0
  n_ne : n ≠ 0
  equal : m • P.q x = n • Q.q y

variable {P Q} {m n : ℕ}

/-- Lengths of the projected coroots divided by their respective kernel
orders transform by exactly the relative index of the two lattices. -/
theorem RankOne.length_ratio (h : P.RankOne Q L x y m n)
    (hc : (Q.lattice L).Commensurable (P.lattice L)) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : E} (he : m • a = n • b) :
    ‖a‖ / P.rootIndex L x = (relativeIndex (Q.lattice L) (P.lattice L) : ℝ) *
      (‖b‖ / Q.rootIndex L y) := by
  have ht := Transverse.relative_index hc
    (show P.q x ∈ P.lattice L from ⟨x, h.left, rfl⟩)
    (show Q.q y ∈ Q.lattice L from ⟨y, h.right, rfl⟩)
    h.ne_left h.ne_right h.finite_left h.finite_right h.m_ne h.n_ne h.equal
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h.m_ne
  have hp : ((zmultiples (P.q x)).relIndex (P.lattice L) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr h.finite_left.relIndex_ne_zero
  have hq : ((zmultiples (Q.q y)).relIndex (Q.lattice L) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr h.finite_right.relIndex_ne_zero
  have hnorm := congrArg norm he
  rw [← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ n b, norm_smul,
    norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Nat.cast_nonneg _)] at hnorm
  rw [ht, P.rootIndex_eq h.left h.finite_left, Q.rootIndex_eq h.right h.finite_right]
  push_cast
  field_simp
  nlinarith

end CenterPresentation
end Langlands.Endoscopy.Weighted
