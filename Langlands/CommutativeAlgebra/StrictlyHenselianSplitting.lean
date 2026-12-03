import Langlands.MathlibBase
import WeilConjectures.Mathlib.RingTheory.Henselian

/-!
# Splitting of polynomials with separable reduction over strictly henselian rings

Over a strictly henselian local ring `A`, a monic polynomial whose reduction modulo the maximal
ideal is separable is a product of linear factors `X - r`: the reduction has a root in the
separably closed residue field, Hensel's lemma lifts it to a root of the polynomial, and the
quotient by the corresponding linear factor again has separable reduction. Consequently, for a
ring map `φ : A → B` to a domain, every root in `B` of the image of such a polynomial lies in
the image of `φ`. The polynomial `X ^ q - X` with `q = 0` in the residue field is an example.
-/

noncomputable section

open Polynomial IsLocalRing

namespace Langlands.CommutativeAlgebra

variable {A : Type*} [CommRing A]

/-- **Splitting over a strictly henselian local ring.** A monic polynomial whose reduction modulo
the maximal ideal is separable is a product of linear factors `X - r`. -/
theorem exists_multiset_eq_prod_X_sub_C_of_separable_map_residue
    [IsStrictlyHenselianLocalRing A] (f : A[X]) (hf : f.Monic)
    (hs : (f.map (residue A)).Separable) :
    ∃ s : Multiset A, f = (s.map fun r => X - C r).prod := by
  induction hn : f.natDegree generalizing f with
  | zero =>
    refine ⟨0, ?_⟩
    rw [Multiset.map_zero, Multiset.prod_zero]
    exact eq_one_of_monic_natDegree_zero hf hn
  | succ n ih =>
    have hdeg : (f.map (residue A)).degree ≠ 0 := by
      rw [degree_eq_natDegree (hf.map (residue A)).ne_zero, hf.natDegree_map (residue A), hn]
      exact_mod_cast Nat.succ_ne_zero n
    obtain ⟨r₀', hr₀'⟩ := IsSepClosed.exists_root _ hdeg hs
    obtain ⟨r₀, rfl⟩ := residue_surjective r₀'
    have h₁ : f.eval r₀ ∈ maximalIdeal A := by
      rw [← residue_eq_zero_iff, ← eval₂_hom, ← eval_map]
      exact hr₀'
    have h₂ : IsUnit (f.derivative.eval r₀) := by
      rw [← isUnit_map_iff (residue A), ← eval₂_hom, ← eval_map, ← derivative_map]
      refine Ne.isUnit ?_
      have := hs.eval₂_derivative_ne_zero (RingHom.id _) (by rw [eval₂_id]; exact hr₀')
      rwa [eval₂_id] at this
    obtain ⟨r, hr, -⟩ := HenselianLocalRing.is_henselian f hf r₀ h₁ h₂
    have hfac : (X - C r) * (f /ₘ (X - C r)) = f := mul_divByMonic_eq_iff_isRoot.2 hr
    have hgm : (f /ₘ (X - C r)).Monic := (monic_X_sub_C r).of_mul_monic_left (by rw [hfac]; exact hf)
    have hgdeg : (f /ₘ (X - C r)).natDegree = n := by
      have h := congrArg natDegree hfac
      rw [(monic_X_sub_C r).natDegree_mul hgm, natDegree_X_sub_C, hn] at h
      omega
    have hgs : ((f /ₘ (X - C r)).map (residue A)).Separable := by
      rw [← hfac, Polynomial.map_mul] at hs
      exact hs.of_mul_right
    obtain ⟨s, hs'⟩ := ih _ hgm hgs hgdeg
    refine ⟨r ::ₘ s, ?_⟩
    rw [Multiset.map_cons, Multiset.prod_cons, ← hs', hfac]

/-- **Roots of polynomials with separable reduction come from a strictly henselian ring.** Let
`φ : A → B` be a ring map from a strictly henselian local ring to a domain, and `f` a monic
polynomial over `A` whose reduction is separable. Every root in `B` of the image of `f` lies in
the image of `φ`. -/
theorem mem_range_of_isRoot_map_of_separable_map_residue
    [IsStrictlyHenselianLocalRing A] {B : Type*} [CommRing B] [IsDomain B] (φ : A →+* B)
    (f : A[X]) (hf : f.Monic) (hs : (f.map (residue A)).Separable) {b : B}
    (hb : (f.map φ).IsRoot b) : b ∈ φ.range := by
  obtain ⟨s, rfl⟩ := exists_multiset_eq_prod_X_sub_C_of_separable_map_residue f hf hs
  rw [IsRoot, Polynomial.map_multiset_prod, Multiset.map_map, eval_multiset_prod,
    Multiset.map_map, Multiset.prod_eq_zero_iff] at hb
  obtain ⟨r, hr, h⟩ := Multiset.mem_map.1 hb
  simp only [Function.comp_apply, Polynomial.map_sub, map_X, map_C, eval_sub, eval_X,
    eval_C] at h
  exact ⟨r, (sub_eq_zero.1 h).symm⟩

/-- The polynomial `X ^ q - X` is separable over a ring in which `q` vanishes. -/
theorem separable_X_pow_sub_X_of_natCast_eq_zero {R : Type*} [CommRing R] {q : ℕ}
    (hq : (q : R) = 0) : (X ^ q - X : R[X]).Separable := by
  refine ⟨1, X ^ q - X - 1, ?_⟩
  have h : (q : R[X]) = 0 := by rw [← map_natCast C, hq, map_zero]
  rw [derivative_sub, derivative_X_pow, derivative_X, C_eq_natCast, h]
  ring

/-- **Solutions of `b ^ q = b` come from a strictly henselian ring.** Let `φ : A → B` be a ring
map from a strictly henselian local ring to a domain, and `q > 1` an integer vanishing in `A`.
Every `b ∈ B` with `b ^ q = b` lies in the image of `φ`. -/
theorem mem_range_of_pow_eq_self [IsStrictlyHenselianLocalRing A] {B : Type*} [CommRing B]
    [IsDomain B] (φ : A →+* B) {q : ℕ} (hq1 : 1 < q) (hq : (q : A) = 0) {b : B}
    (hb : b ^ q = b) : b ∈ φ.range := by
  refine mem_range_of_isRoot_map_of_separable_map_residue φ (X ^ q - X)
    (monic_X_pow_sub (by rw [degree_X]; exact_mod_cast hq1)) ?_ ?_
  · rw [Polynomial.map_sub, Polynomial.map_pow, map_X]
    exact separable_X_pow_sub_X_of_natCast_eq_zero (by rw [← map_natCast (residue A), hq,
      map_zero])
  · rw [IsRoot, Polynomial.map_sub, Polynomial.map_pow, map_X, eval_sub, eval_pow, eval_X, hb,
      sub_self]

end Langlands.CommutativeAlgebra
