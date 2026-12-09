import Langlands.Covering.KazhdanPatterson.KPNumberFieldAdelicCover
import Langlands.KTheory.NumberFieldHilbertSymbol
import Nyll.ClassFieldTheory.GlobalClassFieldTheory.ClassFieldAxiom.IdeleClassPowerLocalUnitQuotient.SupportedIdeleIndex

/-! # Product of the local power-class masses at a simple-root divisor -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open NumberField IsDedekindDomain KummerTheory KTheory
open GlobalClassFieldTheory.ClassFieldAxiom

universe u

variable {K : Type u} [Field K] [NumberField K]

/-- The archimedean mass per power class. At a real place and degree one
both rays are in the same class. -/
def kpSimpleDivisorInfiniteClassMass (n : ℕ) (w : InfinitePlace K) : ℝ := by
  classical
  exact (n : ℝ) / ((if w.IsReal ∧ Even n then 2 else 1 : ℕ) : ℝ)

/-- The product of the limiting masses per power class, over the finite selected
places and all infinite places, is `n` to the negative number of those places. -/
def KPSimpleDivisorMassProductStatement : Prop :=
  ∀ (n : ℕ+) (S : Finset (HeightOneSpectrum (𝓞 K))),
    (primitiveRoots (n : ℕ) K).Nonempty →
    (∀ v ∉ S, Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) (n : ℕ)) →
    (∏ w : InfinitePlace K, kpSimpleDivisorInfiniteClassMass (n : ℕ) w) *
      (∏ v : S, HeightOneSpectrum.adicAbv K v.1 (n.val : K) / (n.val : ℝ)) =
      ((n.val : ℝ) ^ totalPlaceCard (K := K) S)⁻¹

theorem kpSimpleDivisorMassProduct : KPSimpleDivisorMassProductStatement (K := K) := by
  classical
  intro n S hζ hS
  have hnK : (n.val : K) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt n.pos)
  have hn : (n.val : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt n.pos)
  let A (v : HeightOneSpectrum (𝓞 K)) : ℝ := HeightOneSpectrum.adicAbv K v (n.val : K)
  have hsupport : Function.mulSupport A ⊆ S := by
    intro v hv
    by_contra hvS
    exact hv (hS v hvS)
  have hfinite : (∏ v : S, A v.1) = ((n.val : ℝ) ^ Module.finrank ℚ K)⁻¹ := by
    have h := NumberField.FinitePlace.prod_eq_inv_abs_norm hnK
    rw [← finprod_comp_equiv NumberField.FinitePlace.equivHeightOneSpectrum.symm] at h
    have heq (v : HeightOneSpectrum (𝓞 K)) :
        NumberField.FinitePlace.equivHeightOneSpectrum.symm v (n.val : K) = A v := by
      simp only [NumberField.FinitePlace.equivHeightOneSpectrum_symm_apply,
        NumberField.FinitePlace.norm_embedding, NumberField.HeightOneSpectrum.adicAbv_def, A]
    simp_rw [heq] at h
    rw [Algebra.norm_natCast, Rat.cast_inv, Rat.cast_abs, Rat.cast_pow, Rat.cast_natCast,
      abs_of_nonneg (by positivity : 0 ≤ (n.val : ℝ) ^ Module.finrank ℚ K)] at h
    rw [Finset.prod_coe_sort, ← finprod_eq_prod_of_mulSupport_subset A hsupport]
    exact h
  let signIndex (w : InfinitePlace K) : ℕ := if w.IsReal ∧ Even (n : ℕ) then 2 else 1
  let b : ℝ := ∏ w, (signIndex w : ℝ)
  have hb : b ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro w _
    simp only [signIndex]
    split <;> norm_num
  have hsign : b * (n.val : ℝ) ^ Module.finrank ℚ K =
      (n.val : ℝ) ^ (2 * Fintype.card (InfinitePlace K)) := by
    simpa only [Nat.cast_mul, Nat.cast_prod, Nat.cast_pow, b, signIndex] using
      congrArg (fun x : ℕ => (x : ℝ))
        (prod_infinitePlace_nthPowerIndex_mul_natDegree (K := K) n hζ)
  have harch : (∏ w : InfinitePlace K, kpSimpleDivisorInfiniteClassMass (n : ℕ) w) =
      (n.val : ℝ) ^ Fintype.card (InfinitePlace K) / b := by
    simp only [kpSimpleDivisorInfiniteClassMass, signIndex,
      Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, b]
  rw [harch]
  change _ * (∏ v : S, A v.1 / (n.val : ℝ)) = _
  rw [Finset.prod_div_distrib, hfinite, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  calc
    _ = (n.val : ℝ) ^ Fintype.card (InfinitePlace K) /
        ((b * (n.val : ℝ) ^ Module.finrank ℚ K) * (n.val : ℝ) ^ S.card) := by
          field_simp
    _ = _ := by
      rw [hsign, two_mul, pow_add, mul_assoc, ← pow_add, totalPlaceCard, div_mul_eq_div_div]
      rw [div_self (pow_ne_zero _ hn), one_div]

end Langlands.KazhdanPatterson
