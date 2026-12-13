import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.GroupTheory.PGroup
import Mathlib.RingTheory.WittVector.Identities

/-! # The cyclic diagonal calculation for Witt sums -/

noncomputable section

open MulAction
open scoped BigOperators Classical

namespace Langlands.WittCovector

section FixedPoints

variable {p : ℕ} [Fact p.Prime] {G X R : Type*} [Group G] [Fintype X] [MulAction G X]
  [CommRing R] [CharP R p]

omit [Fintype X] in
private theorem mem_fixedPoints_of_orbit_iff {a : X} (x : orbit G a) :
    (x : X) ∈ fixedPoints G X ↔ a ∈ fixedPoints G X := by
  obtain ⟨g, hg⟩ := x.property
  constructor
  · intro hx
    change ∀ h : G, h • (x : X) = x at hx
    have he : a = x := by
      calc
        a = g⁻¹ • (g • a) := (inv_smul_smul g a).symm
        _ = g⁻¹ • (x : X) := congrArg (g⁻¹ • ·) hg
        _ = x := hx g⁻¹
    rw [he]
    exact hx
  · intro ha
    change ∀ h : G, h • a = a at ha
    have he : (x : X) = a := hg.symm.trans (ha g)
    rw [he]
    exact ha

/-- In characteristic `p`, an invariant sum over a finite `p`-group
action retains the fixed points. -/
theorem sum_invariant_eq_fixed (hG : IsPGroup p G) (f : X → R)
    (hf : ∀ (g : G) (x : X), f (g • x) = f x) :
    (∑ x : X, f x) = ∑ x : X, if x ∈ fixedPoints G X then f x else 0 := by
  classical
  let e := selfEquivSigmaOrbits G X
  have hsplit (w : X → R) :
      (∑ x : X, w x) = ∑ q : Quotient (orbitRel G X), ∑ x : orbit G q.out, w x := by
    simpa only [Fintype.sum_sigma] using
      Fintype.sum_equiv e w (fun z => w z.2.val) (fun _ => rfl)
  rw [hsplit, hsplit]
  apply Finset.sum_congr rfl
  intro q _
  by_cases hq : q.out ∈ fixedPoints G X
  · simp only [fun (x : orbit G q.out) => (mem_fixedPoints_of_orbit_iff x).mpr hq, ite_true]
  · have hn (x : orbit G q.out) : (x : X) ∉ fixedPoints G X :=
      fun hx => hq ((mem_fixedPoints_of_orbit_iff x).mp hx)
    simp only [hn, ite_false, Finset.sum_const_zero]
    obtain ⟨n, hn⟩ := hG.card_orbit q.out
    have hn' : Fintype.card (orbit G q.out) = p ^ n :=
      (Nat.card_eq_fintype_card).symm.trans hn
    have hd : p ∣ Fintype.card (orbit G q.out) := by
      cases n with
      | zero => exact (hq (mem_fixedPoints_iff_card_orbit_eq_one.mpr (by simpa using hn'))).elim
      | succ n => rw [hn', pow_succ]; exact dvd_mul_left _ _
    have hconst (x : orbit G q.out) : f x = f q.out := by
      obtain ⟨g, hg⟩ := x.property
      exact (congrArg f hg).symm.trans (hf g q.out)
    simp only [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      (CharP.cast_eq_zero_iff R p _).mpr hd, zero_mul]

end FixedPoints

section Monomials

variable (p : ℕ) [Fact p.Prime]

local notation "Rows" => ZMod p
local notation "Cycle" => Multiplicative (ZMod p)
local notation "Vars" => ZMod p × ℕ
local notation "Exponents" => (ZMod p × ℕ) →₀ ℕ

private local instance nonzeroPrime : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩

/-- Rotate the first index, leaving the Witt coordinate index fixed. -/
def rotateRow (g : Cycle) : Vars ≃ Vars where
  toFun x := (g.toAdd + x.1, x.2)
  invFun x := (-g.toAdd + x.1, x.2)
  left_inv x := by simp
  right_inv x := by simp

private theorem rotateRow_mul (g h : Cycle) :
    (rotateRow p (g * h) : Vars → Vars) = rotateRow p g ∘ rotateRow p h := by
  funext x
  change (g.toAdd + h.toAdd + x.1, x.2) = (g.toAdd + (h.toAdd + x.1), x.2)
  rw [add_assoc]

private local instance rotateExponents : MulAction Cycle Exponents where
  smul g m := m.mapDomain (rotateRow p g)
  one_smul m := by
    change Finsupp.mapDomain (rotateRow p 1) m = m
    have h : (rotateRow p 1 : Vars → Vars) = id := by
      funext x
      change ((0 : Rows) + x.1, x.2) = x
      simp
    rw [h, Finsupp.mapDomain_id]
  mul_smul g h m := by
    change Finsupp.mapDomain (rotateRow p (g * h)) m =
      Finsupp.mapDomain (rotateRow p g) (Finsupp.mapDomain (rotateRow p h) m)
    rw [rotateRow_mul, Finsupp.mapDomain_comp]

private theorem row_apply_of_fixed {m : Exponents} (hm : m ∈ fixedPoints Cycle Exponents)
    (i : Rows) (j : ℕ) : m (i, j) = m (0, j) := by
  have h : Finsupp.mapDomain (rotateRow p (Multiplicative.ofAdd i)) m = m :=
    hm (Multiplicative.ofAdd i)
  have he := Finsupp.mapDomain_apply_of_injective
    (rotateRow p (Multiplicative.ofAdd i)).injective m (0, j)
  rw [h] at he
  simpa [rotateRow] using he

private def rowEmbedding (i : Rows) : ℕ ↪ Vars :=
  ⟨fun j => (i, j), fun _ _ h => congrArg Prod.snd h⟩

private def firstRow (m : Exponents) : ℕ →₀ ℕ :=
  m.comapDomain (rowEmbedding p (0 : Rows)) (rowEmbedding p (0 : Rows)).injective.injOn

private theorem firstRow_apply (m : Exponents) (j : ℕ) : firstRow p m j = m (0, j) :=
  rfl

private theorem fixed_sum_rows {m : Exponents} (hm : m ∈ fixedPoints Cycle Exponents) :
    m = ∑ i : Rows, (firstRow p m).mapDomain (rowEmbedding p i) := by
  ext ⟨i, j⟩
  rw [Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single i]
  · rw [show (i, j) = rowEmbedding p i j from rfl, Finsupp.mapDomain_apply_of_injective
      (rowEmbedding p i).injective, firstRow_apply]
    exact row_apply_of_fixed p hm i j
  · intro l _ hl
    apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨z, hz⟩
    exact hl (congrArg Prod.fst hz)
  · simp

private theorem diagonal_of_fixed {m : Exponents} (hm : m ∈ fixedPoints Cycle Exponents) :
    m.mapDomain Prod.snd = p • firstRow p m := by
  conv_lhs => rw [fixed_sum_rows p hm, Finsupp.mapDomain_finsetSum]
  have h (i : Rows) : ((firstRow p m).mapDomain (rowEmbedding p i)).mapDomain Prod.snd =
      firstRow p m := by
    rw [← Finsupp.mapDomain_comp]
    exact Finsupp.mapDomain_id
  simp only [h, Finset.sum_const, Finset.card_univ, ZMod.card]

private theorem diag_injective_of_fixed {m n : Exponents}
    (hm : m ∈ fixedPoints Cycle Exponents) (hn : n ∈ fixedPoints Cycle Exponents)
    (h : m.mapDomain Prod.snd = n.mapDomain Prod.snd) : m = n := by
  rw [diagonal_of_fixed p hm, diagonal_of_fixed p hn] at h
  have hr : firstRow p m = firstRow p n := by
    ext j
    have hj := congrArg (fun z : ℕ →₀ ℕ => z j) h
    simp only [Finsupp.smul_apply, nsmul_eq_mul] at hj
    exact Nat.eq_of_mul_eq_mul_left (Fact.out : p.Prime).pos hj
  rw [fixed_sum_rows p hm, fixed_sum_rows p hn, hr]

section Polynomial

open MvPolynomial

variable {k R : Type*} [Field k] [CharP k p] [CommRing R] [CharP R p] [Module k R]

local notation "Poly" => MvPolynomial (ZMod p × ℕ) k

omit [CharP k p] in
private theorem coeff_rotateRow (P : Poly) (hP : ∀ g : Cycle, rename (rotateRow p g) P = P)
    (g : Cycle) (m : Exponents) : P.coeff (g • m) = P.coeff m := by
  change P.coeff (m.mapDomain (rotateRow p g)) = _
  calc
    P.coeff (m.mapDomain (rotateRow p g)) =
        (rename (rotateRow p g) P).coeff (m.mapDomain (rotateRow p g)) :=
      congrArg (fun Q : Poly => Q.coeff (m.mapDomain (rotateRow p g))) (hP g).symm
    _ = P.coeff m := coeff_rename_mapDomain _ (rotateRow p g).injective _ _

private abbrev supportAction (P : Poly) (hP : ∀ g : Cycle, rename (rotateRow p g) P = P) :
    MulAction Cycle P.support where
  smul g m := ⟨g • m.val, by
    apply mem_support_iff.mpr
    rw [coeff_rotateRow p P hP]
    exact mem_support_iff.mp m.property⟩
  one_smul m := Subtype.ext (one_smul _ m.val)
  mul_smul g h m := Subtype.ext (mul_smul g h m.val)

private theorem isPGroup_rows : IsPGroup p Cycle := by
  apply IsPGroup.of_card (n := 1)
  change Nat.card Rows = p ^ 1
  rw [Nat.card_eq_fintype_card, ZMod.card, pow_one]

omit [CharP k p] in
private theorem sum_terms_on_fixed (P : Poly) (hP : ∀ g : Cycle, rename (rotateRow p g) P = P)
    (L : Poly →ₗ[k] R) (hL : ∀ (g : Cycle) (Q : Poly), L (rename (rotateRow p g) Q) = L Q) :
    L P = ∑ m : P.support, if m.val ∈ fixedPoints Cycle Exponents then
      L (monomial m.val (P.coeff m.val)) else 0 := by
  let : MulAction Cycle P.support := supportAction p P hP
  let f (m : P.support) := L (monomial m.val (P.coeff m.val))
  have hf (g : Cycle) (m : P.support) : f (g • m) = f m := by
    change L (monomial (g • m.val) (P.coeff (g • m.val))) = L (monomial m.val (P.coeff m.val))
    rw [coeff_rotateRow p P hP]
    exact (congrArg L (rename_monomial (rotateRow p g) m.val (P.coeff m.val))).symm.trans (hL g _)
  have hfixed (m : P.support) : m ∈ fixedPoints Cycle P.support ↔
      m.val ∈ fixedPoints Cycle Exponents := by
    constructor
    · intro hm g
      exact congrArg Subtype.val (hm g)
    · intro hm g
      exact Subtype.ext (hm g)
  calc
    L P = ∑ m : P.support, f m := by
      conv_lhs => rw [P.as_sum]
      rw [map_sum]
      exact (Finset.sum_coe_sort P.support (fun m => L (monomial m (P.coeff m)))).symm
    _ = _ := by
      simpa only [hfixed, f] using sum_invariant_eq_fixed (isPGroup_rows p) f hf

/-- Invariant polynomials with zero diagonal have zero value under any
rotation-invariant linear evaluation in characteristic `p`. -/
theorem linear_eq_zero_of_rename_zero (P : Poly)
    (hP : ∀ g : Cycle, rename (rotateRow p g) P = P) (hdiag : rename Prod.snd P = 0)
    (L : Poly →ₗ[k] R) (hL : ∀ (g : Cycle) (Q : Poly), L (rename (rotateRow p g) Q) = L Q) :
    L P = 0 := by
  let diag : Poly →ₐ[k] MvPolynomial ℕ k := rename Prod.snd
  let : CharP (MvPolynomial ℕ k) p :=
    charP_of_injective_algebraMap (algebraMap k (MvPolynomial ℕ k)).injective p
  have hd (g : Cycle) (Q : Poly) : diag (rename (rotateRow p g) Q) = diag Q := by
    change ((rename Prod.snd).comp (rename (rotateRow p g))) Q = _
    rw [rename_comp_rename]
    rfl
  have hm (m : P.support) (hfix : m.val ∈ fixedPoints Cycle Exponents) : False := by
    have hs := sum_terms_on_fixed p P hP diag.toLinearMap hd
    change diag P = _ at hs
    rw [show diag P = 0 from hdiag] at hs
    have he := congrArg (lcoeff k (m.val.mapDomain Prod.snd)) hs
    rw [map_zero, map_sum] at he
    have hsum : (∑ j : P.support, lcoeff k (m.val.mapDomain Prod.snd)
        (if j.val ∈ fixedPoints Cycle Exponents then diag (monomial j.val (P.coeff j.val)) else 0)) =
        P.coeff m.val := by
      rw [Finset.sum_eq_single m]
      · simp only [hfix, ite_true, lcoeff_apply, diag, rename_monomial, coeff_monomial,
          ite_true]
      · intro j _ hj
        by_cases hjf : j.val ∈ fixedPoints Cycle Exponents
        · have hne : j.val.mapDomain Prod.snd ≠ m.val.mapDomain Prod.snd := fun h =>
            hj (Subtype.ext (diag_injective_of_fixed p hjf hfix h))
          simp only [hjf, ite_true, lcoeff_apply, diag, rename_monomial, coeff_monomial,
            hne, ite_false]
        · simp only [hjf, ite_false, map_zero]
      · simp
    exact mem_support_iff.mp m.property (he.trans hsum).symm
  rw [sum_terms_on_fixed p P hP L hL]
  simp only [show ∀ m : P.support, m.val ∉ fixedPoints Cycle Exponents from hm, ite_false,
    Finset.sum_const_zero]

end Polynomial

section WittSum

open MvPolynomial

variable (k : Type*) [Field k] [CharP k p]

local notation "Poly" => MvPolynomial (ZMod p × ℕ) k

/-- Sum of the `p` universal Witt vectors whose variables are indexed
by their row and Witt coordinate. -/
def universalWittSum : WittVector p Poly :=
  ∑ r : Rows, WittVector.mk p (fun j => X (r, j))

omit [CharP k p] in
theorem map_universalWittSum {B : Type*} [CommRing B] [Algebra k B] (f : Poly →ₐ[k] B) :
    WittVector.map f.toRingHom (universalWittSum p k) =
      ∑ r : Rows, WittVector.mk p (fun j => f (X (r, j))) := by
  rw [universalWittSum, map_sum]
  apply Finset.sum_congr rfl
  intro r _
  apply WittVector.ext
  intro j
  rfl

omit [CharP k p] in
private theorem universalWittSum_coeff_rotate (g : Cycle) (j : ℕ) :
    rename (rotateRow p g) ((universalWittSum p k).coeff j) =
      (universalWittSum p k).coeff j := by
  have h : WittVector.map (rename (rotateRow p g) : Poly →ₐ[k] Poly).toRingHom
      (universalWittSum p k) = universalWittSum p k := by
    rw [map_universalWittSum]
    simp only [rename_X]
    exact Equiv.sum_comp (Equiv.addLeft g.toAdd) (fun r => WittVector.mk p (fun j => X (r, j)))
  exact congrArg (fun w : WittVector p Poly => w.coeff j) h

private theorem universalWittSum_coeff_diagonal (n : ℕ) :
    rename Prod.snd ((universalWittSum p k).coeff (n + 1)) = (X n : MvPolynomial ℕ k) ^ p := by
  let : CharP (MvPolynomial ℕ k) p :=
    charP_of_injective_algebraMap (algebraMap k (MvPolynomial ℕ k)).injective p
  change (WittVector.map (rename Prod.snd : Poly →ₐ[k] MvPolynomial ℕ k).toRingHom
    (universalWittSum p k)).coeff (n + 1) = _
  rw [map_universalWittSum]
  simp only [rename_X, Finset.sum_const, Finset.card_univ, ZMod.card]
  rw [nsmul_eq_mul, mul_comm, ← WittVector.frobenius_verschiebung,
    WittVector.coeff_frobenius_charP, WittVector.verschiebung_coeff_succ]
  rfl

/-- Rotation-invariant linear evaluation of the `(n+1)`st coefficient of
the universal sum agrees with evaluation of the product of the `n`th entries. -/
theorem linear_universalWittSum_coeff_succ {B : Type*} [CommRing B] [CharP B p] [Module k B]
    (L : Poly →ₗ[k] B) (hL : ∀ (g : Cycle) (Q : Poly), L (rename (rotateRow p g) Q) = L Q)
    (n : ℕ) :
    L ((universalWittSum p k).coeff (n + 1)) = L (∏ r : Rows, X (r, n)) := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply linear_eq_zero_of_rename_zero p _ _ _ L hL
  · intro g
    rw [map_sub, universalWittSum_coeff_rotate, map_prod]
    simp only [rename_X]
    rw [show (∏ r : Rows, (X (rotateRow p g (r, n)) : Poly)) = ∏ r : Rows, X (r, n) from
      Equiv.prod_comp (Equiv.addLeft g.toAdd) (fun r => X (r, n))]
  · rw [map_sub, universalWittSum_coeff_diagonal, map_prod]
    simp only [rename_X, Finset.prod_const, Finset.card_univ, ZMod.card, sub_self]

end WittSum

end Monomials

end Langlands.WittCovector
