import Langlands.Ngo.ToralDiscriminant
import Langlands.Ngo.ToralRootPrimeProof
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # The reduced discriminant on the split toral quotient -/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry
open scoped TensorProduct

universe u v w z

namespace Langlands.Ngo

section

variable {k : Type u} [Field k] {ι : Type v} {X : Type w} {Y : Type z}
  [AddCommGroup X] [AddCommGroup Y] {P : RootDatum ι X Y}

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

private lemma discrim_radical [Fintype ι] {b : P.Base} (hk : GoodCharacteristic k b)
    (hp : ∀ i, Prime (toralLinear k (P.root i)))
    (hd : ∀ i j, toralLinear k (P.root i) ∣ toralLinear k (P.root j) ↔
      i = j ∨ P.root i = -P.root j)
    (hne : (rootDiscriminant k P).val ≠ 0) : (Ideal.span {rootDiscriminant k P}).IsRadical := by
  rintro a ⟨n, hn⟩
  rw [Ideal.mem_span_singleton] at hn ⊢
  have hav : (rootDiscriminant k P).val ∣ a.val ^ n := by
    simpa only [map_pow] using! map_dvd (toralInvariants k P).val hn
  apply invariant_dvd hne
  rw [rootDiscriminant_val] at hav ⊢
  apply root_prod_dvd a.val hp hd
  intro i
  apply root_sq_dvd i (hk.two_ne_zero i) (hp i) a
  exact (hp i).dvd_of_dvd_pow ((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).trans hav)

end

/-- Ngô's split discriminant is reduced on the quotient. Its regular open is dense,
and its inverse image is precisely the simultaneous nonvanishing locus of the roots. -/
theorem toralDiscriminant : ToralDiscriminantStatement.{u,v,z} := by
  intro k _ ι _ X Y _ _ _ _ _ _ P _ b hk
  obtain ⟨hp, hd⟩ := toralRootPrime k ι X Y P b hk
  let := Fintype.ofFinite ι
  have hne : (rootDiscriminant k P).val ≠ 0 := by
    rw [rootDiscriminant_val]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => (hp i).ne_zero
  have hn : rootDiscriminant k P ≠ 0 := fun h => hne (congrArg Subtype.val h)
  have hnonempty : (PrimeSpectrum.basicOpen (rootDiscriminant k P) :
      Set (PrimeSpectrum (toralInvariants k P))).Nonempty := by
    refine ⟨⟨⊥, Ideal.isPrime_bot⟩, ?_⟩
    exact fun h => hn (Ideal.mem_bot.mp h)
  have hdense := (PrimeSpectrum.basicOpen (rootDiscriminant k P)).isOpen.dense hnonempty
  refine ⟨mem_nonZeroDivisors_iff_ne_zero.mpr hn, discrim_radical hk hp hd hne,
    hdense, hnonempty, ?_, ?_⟩
  · intro h
    have hunit : rootDiscriminant k P = 1 := by
      apply Subtype.ext
      rw [rootDiscriminant_val]
      simp
    refine ⟨hunit, ?_⟩
    change PrimeSpectrum.basicOpen (rootDiscriminant k P) = ⊤
    rw [hunit, PrimeSpectrum.basicOpen_one]
  · change PrimeSpectrum.basicOpen (rootDiscriminant k P).val = _
    rw [rootDiscriminant_val]
    apply SetLike.coe_injective
    rw [TopologicalSpace.Opens.coe_iInf]
    ext x
    simp only [SetLike.mem_coe, PrimeSpectrum.mem_basicOpen, Set.mem_iInter,
      Ideal.IsPrime.prod_mem_iff, Finset.mem_univ, true_and, not_exists]

end Langlands.Ngo
