import Langlands.Endoscopy.Weighted.TameRootFactors
import Langlands.Ngo.ComplementaryRootsProof
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Squarefree.Basic

/-! # Reduced discriminant on the quotient by a root subsystem -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Ngo
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000

variable (k : Type*) [Field k] {ι J X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (G : RootDatum ι X Y) (H : RootDatum J X Y)

/-- A half-product of the complementary roots on the subsystem quotient,
with its factorization and reducedness properties. -/
structure TameResultant [Finite ι] [Finite J] where
  half : Finset X
  isHalf : IsComplementaryHalf G H half
  value : toralInvariants k H
  factors : value.val = ∏ x ∈ half, toralLinear k x
  ambient : (rootDiscriminant k G).val =
    (rootDiscriminant k H).val * (-1) ^ half.card * value.val ^ 2
  squarefree : Squarefree value.val
  reduced : Squarefree (rootDiscriminant k H * value)

namespace TameResultant
variable {k G H}

section
variable {P : RootDatum ι X Y}

-- Reflection and divisibility arguments adapted from Langlands.Ngo.ToralDiscriminantProof.
/-- The reflection in a root induces the identity modulo the corresponding linear form. -/
private lemma reflection_mod_root (i : ι) (y : toralAlgebra k X) :
    let q := Ideal.Quotient.mkₐ k (Ideal.span {toralLinear k (P.root i)})
    q (toralAction k P (RootPairing.weylGroup.ofIdx P i) y) = q y := by
  let q := Ideal.Quotient.mkₐ k (Ideal.span {toralLinear k (P.root i)})
  have hq : q (toralLinear k (P.root i)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  suffices h : q.comp (toralAction k P (RootPairing.weylGroup.ofIdx P i)) = q from
    DFunLike.congr_fun h y
  apply toralAlgHom_ext
  intro x
  rw [AlgHom.comp_apply, toralAction_linear]
  change q (toralLinear k (P.reflection i x)) = q (toralLinear k x)
  have hx : toralLinear k (P.reflection i x) =
      toralLinear k x - P.coroot' i x • toralLinear k (P.root i) := by
    unfold toralLinear
    rw [P.reflection_apply, TensorProduct.tmul_sub, TensorProduct.tmul_smul, map_sub, map_zsmul]
  rw [hx, map_sub, map_zsmul, hq, smul_zero, sub_zero]

/-- A root dividing an invariant divides it at least twice. -/
private lemma root_sq_dvd (i : ι) (h2 : (2 : k) ≠ 0)
    (hp : Prime (toralLinear k (P.root i))) (a : toralInvariants k P)
    (hd : toralLinear k (P.root i) ∣ a.val) : toralLinear k (P.root i) ^ 2 ∣ a.val := by
  let r := toralLinear k (P.root i)
  let w := RootPairing.weylGroup.ofIdx P i
  have hr : toralAction k P w r = -r := by
    rw [show r = toralLinear k (P.root i) from rfl, toralAction_linear]
    change toralLinear k (P.reflection i (P.root i)) = _
    simp only [P.reflection_apply_self, toralLinear, TensorProduct.tmul_neg, map_neg]
  obtain ⟨y, hy⟩ := hd
  have ha : toralAction k P w a.val = a.val := a.property w
  change a.val = r * y at hy
  rw [hy, map_mul, hr, neg_mul, ← mul_neg] at ha
  have hneg : toralAction k P w y = -y := neg_eq_iff_eq_neg.mp (mul_left_cancel₀ hp.ne_zero ha)
  let q := Ideal.Quotient.mkₐ k (Ideal.span {r})
  have he : q (toralAction k P w y) = q y := reflection_mod_root i y
  rw [hneg, map_neg] at he
  have hz : (2 : k) • q y = 0 := by
    rw [two_smul]
    exact neg_eq_iff_add_eq_zero.mp he
  have hdy : r ∣ y := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp
    ((smul_eq_zero.mp hz).resolve_left h2))
  rw [hy, pow_two]
  exact mul_dvd_mul_left _ hdy

/-- Each root line contributes at most two factors to any subproduct. -/
private lemma root_prod_dvd (a : toralAlgebra k X)
    (hp : ∀ i, Prime (toralLinear k (P.root i)))
    (hd : ∀ i j, toralLinear k (P.root i) ∣ toralLinear k (P.root j) ↔
      i = j ∨ P.root i = -P.root j)
    (hsq : ∀ i, toralLinear k (P.root i) ^ 2 ∣ a) (s : Finset ι) :
    ∏ i ∈ s, toralLinear k (P.root i) ∣ a := by
  classical
  let f := fun i => toralLinear k (P.root i)
  change s.prod f ∣ a
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · simp
    let j := P.reflectionPerm i i
    have hj : P.root j = -P.root i := (P.root_reflectionPerm i i).trans (P.reflection_apply_self i)
    let t := (s.erase i).erase j
    have ht : t ⊂ s := Finset.ssubset_of_subset_of_ssubset (Finset.erase_subset _ _)
      (Finset.erase_ssubset hi)
    have hnd : ¬ f i ∣ t.prod f := by
      intro h
      obtain ⟨l, hl, hdl⟩ := ((hp i).dvd_finsetProd_iff f).mp h
      obtain ⟨hlj, hli⟩ := Finset.mem_erase.mp hl
      rcases (hd i l).mp hdl with h | h
      · exact (Finset.mem_erase.mp hli).1 h.symm
      · exact hlj (P.root.injective ((neg_eq_iff_eq_neg.mpr h).symm.trans hj.symm))
    obtain ⟨z, hz⟩ := ih t ht
    have hz' : f i ^ 2 ∣ z := (hp i).pow_dvd_of_dvd_mul_left 2 hnd (hz ▸ hsq i)
    have hprod : s.prod f ∣ t.prod f * f i ^ 2 := by
      rw [← Finset.mul_prod_erase s f hi]
      by_cases hj' : j ∈ s.erase i
      · have hjf : f j = -f i := by
          simp only [f, hj, toralLinear, TensorProduct.tmul_neg, map_neg]
        rw [← Finset.mul_prod_erase (s.erase i) f hj', hjf, neg_mul, mul_neg, neg_dvd,
          ← mul_assoc, ← pow_two, mul_comm]
      · have ht' : t = s.erase i := Finset.erase_eq_of_notMem hj'
        rw [ht', mul_comm]
        exact mul_dvd_mul_left _ (dvd_pow_self _ (by decide))
    exact hprod.trans (hz.symm ▸ mul_dvd_mul_left (t.prod f) hz')

/-- Divisibility by a nonzero invariant can be checked before taking invariants. -/
private lemma invariant_dvd {d a : toralInvariants k P} (hd : d.val ≠ 0) (h : d.val ∣ a.val) :
    d ∣ a := by
  obtain ⟨y, hy⟩ := h
  have hfix : ∀ w, toralAction k P w y = y := by
    intro w
    have he : toralAction k P w a.val = a.val := a.property w
    rw [hy, map_mul, d.property w] at he
    exact mul_left_cancel₀ hd he
  exact ⟨⟨y, hfix⟩, Subtype.ext hy⟩

end

private theorem squarefree_half (hp : RootFactors k G) {S : Finset X}
    (hs : IsComplementaryHalf G H S) : Squarefree (∏ x ∈ S, toralLinear k x) := by
  classical
  have prime : ∀ x ∈ S, Prime (toralLinear k x) := by
    intro x hx
    obtain ⟨i, rfl⟩ := ((hs.1 x).mpr (.inl hx)).1
    exact hp.prime i
  have sep : ∀ x ∈ S, ∀ y ∈ S, toralLinear k x ∣ toralLinear k y → x = y := by
    intro x hx y hy hd
    obtain ⟨i, rfl⟩ := ((hs.1 x).mpr (.inl hx)).1
    obtain ⟨j, rfl⟩ := ((hs.1 y).mpr (.inl hy)).1
    rcases (hp.divides i j).mp hd with h|h
    · exact congrArg G.root h
    · exact (hs.2 _ hy (h ▸ hx)).elim
  apply IsRadical.squarefree (Finset.prod_ne_zero_iff.mpr fun x hx => (prime x hx).ne_zero)
  intro n a ha
  suffices ∀ t ⊆ S, ∏ x ∈ t, toralLinear k x ∣ a from this S (by rfl)
  intro t
  induction t using Finset.induction_on with
  | empty => simp
  | @insert x t hx ih =>
    intro ht
    have hsx := ht (Finset.mem_insert_self x t)
    have hst := Finset.insert_subset_iff.mp ht |>.2
    obtain ⟨z, hz⟩ := ih hst
    have hxa := (prime x hsx).dvd_of_dvd_pow ((Finset.dvd_prod_of_mem _ hsx).trans ha)
    rw [Finset.prod_insert hx, mul_comm, hz]
    apply mul_dvd_mul_left
    apply ((prime x hsx).dvd_or_dvd (hz ▸ hxa)).resolve_left
    intro h
    obtain ⟨y, hy, hd⟩ := ((prime x hsx).dvd_finsetProd_iff (toralLinear k)).mp h
    exact hx ((sep x hsx y (hst hy) hd).symm ▸ hy)

private theorem reduced_of_factorization [Fintype ι] [Fintype J]
    (hw : IsUnit (Nat.card G.weylGroup : k)) (hp : RootFactors k G)
    {S : Finset X} (hs : IsComplementaryHalf G H S) (r : toralInvariants k H)
    (hr : r.val = ∏ x ∈ S, toralLinear k x)
    (hd : (rootDiscriminant k G).val =
      (rootDiscriminant k H).val * (-1) ^ S.card * r.val ^ 2) :
    Squarefree (rootDiscriminant k H * r) := by
  have hG : (rootDiscriminant k G).val ≠ 0 := by
    rw [rootDiscriminant_val]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => (hp.prime i).ne_zero
  let d := rootDiscriminant k H * r
  have he : (rootDiscriminant k G).val = (-1) ^ S.card * (d.val * r.val) := by
    rw [hd]
    change _ = (-1) ^ S.card * ((rootDiscriminant k H).val * r.val * r.val)
    ring
  rw [he] at hG
  obtain ⟨hd0, hr0⟩ := mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hG).2
  apply IsRadical.squarefree (show d ≠ 0 from fun h => hd0 (congrArg Subtype.val h))
  intro n a ha
  have hav : d.val ∣ a.val ^ n := by
    simpa only [map_pow] using! map_dvd (toralInvariants k H).val ha
  apply invariant_dvd hd0
  apply (mul_dvd_mul_iff_right hr0).mp
  apply dvd_trans (b := (rootDiscriminant k G).val)
  · rw [he]
    exact dvd_mul_left _ _
  rw [rootDiscriminant_val]
  apply root_prod_dvd _ hp.prime hp.divides
  intro i
  have hi := hp.prime i
  by_cases h : G.root i ∈ Set.range H.root
  · obtain ⟨j, hj⟩ := h
    have hdiv : toralLinear k (G.root i) ∣ (rootDiscriminant k H).val := by
      rw [rootDiscriminant_val, ← hj]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    have ha' := hi.dvd_of_dvd_pow ((dvd_mul_of_dvd_left hdiv r.val).trans hav)
    rw [← hj] at hi ha' ⊢
    exact dvd_mul_of_dvd_left (root_sq_dvd j (RootFactors.two_ne_zero hw i) hi a ha') _
  · have hdiv : toralLinear k (G.root i) ∣ r.val := by
      rw [hr]
      rcases (hs.1 _).mp ⟨⟨i, rfl⟩, h⟩ with h'|h'
      · exact Finset.dvd_prod_of_mem _ h'
      · have hj := Finset.dvd_prod_of_mem (toralLinear k) h'
        rwa [show toralLinear k (-G.root i) = -toralLinear k (G.root i) from
          map_neg (toralLinearMap k X) _, neg_dvd] at hj
    have ha' := hi.dvd_of_dvd_pow ((dvd_mul_of_dvd_right hdiv (rootDiscriminant k H).val).trans hav)
    rw [pow_two]
    exact mul_dvd_mul ha' hdiv

theorem exists_of_unit [Finite ι] [Finite J] [Module.Free ℤ X] [G.IsReduced]
    (hw : IsUnit (Nat.card G.weylGroup : k)) (h : IsRootSubdatum G H) :
    Nonempty (TameResultant k G H) := by
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite J
  obtain ⟨_, ⟨S, hs⟩, hprod⟩ := complementaryRoots ι J X Y G H h
  obtain ⟨hfix, _, hfull⟩ := hprod S hs _ (toralLinearMap k X).toAddMonoidHom
  let r : toralInvariants k H := ⟨∏ x ∈ S, toralLinear k x, by
    intro w
    simp only [map_prod, toralAction_linear]
    exact hfix w⟩
  have hd : (rootDiscriminant k G).val =
      (rootDiscriminant k H).val * (-1) ^ S.card * r.val ^ 2 := by
    rw [rootDiscriminant_val, rootDiscriminant_val]
    exact hfull
  have hp := RootFactors.of_unit hw
  exact ⟨⟨S, hs, r, rfl, hd, squarefree_half hp hs, reduced_of_factorization hw hp hs r rfl hd⟩⟩

end TameResultant
end Langlands.Endoscopy.Weighted
