import Langlands.Representation.RealReductive.Instances.ClozelNoncompactUnitaryWeyl
import Langlands.Shimura.PEL.HarrisKottwitzWeylQuotient

/-! # Counting Weyl classes of forms on the compact Cartan subalgebra of `U(n - 1, 1)`

See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

open Langlands.Shimura

variable {n : ℕ}

/-- For injective `lam₀`, the forms `cartanForm (lam₀ ∘ π)` are pairwise distinct. -/
theorem cartanForm_comp_perm_injective {lam₀ : Fin n → ℂ} (hinj : Function.Injective lam₀) :
    Function.Injective fun π : Equiv.Perm (Fin n) => cartanForm (lam₀ ∘ π) := by
  intro π π' h
  have h' : lam₀ ∘ π = lam₀ ∘ π' := cartanForm_injective h
  exact Equiv.ext fun k => hinj (congrFun h' k)

/-- **Weyl conjugacy of `cartanForm (lam₀ ∘ π)`** for injective `lam₀`: `cartanForm (lam₀ ∘ π)` and
`cartanForm (lam₀ ∘ π')` are Weyl conjugate if and only if `π⁻¹` and `π'⁻¹` lie in the same right
coset of the signature Weyl subgroup. -/
theorem isWeylConjugate_cartanForm_comp_iff (hn : 0 < n) {lam₀ : Fin n → ℂ}
    (hinj : Function.Injective lam₀) (π π' : Equiv.Perm (Fin n)) :
    (clozelNoncompactZero n).IsWeylConjugate (clozelCartan n) (cartanForm (lam₀ ∘ π))
        (cartanForm (lam₀ ∘ π')) ↔
      QuotientGroup.rightRel (KottwitzReal.harrisSignatureWeylSubgroup () hn)
        (fun _ => π⁻¹) (fun _ => π'⁻¹) := by
  rw [isWeylConjugate_cartanForm_iff hn, QuotientGroup.rightRel_apply,
    KottwitzReal.mem_harrisSignatureWeylSubgroup_iff]
  constructor
  · rintro ⟨σ, hσ, h⟩ τ i
    have hπ : π = π' * σ := Equiv.ext fun k => hinj (congrFun h k)
    cases τ
    rw [ite_eq_left (show () = () from rfl), Pi.mul_apply, Pi.inv_apply, inv_inv, hπ, ← mul_assoc, inv_mul_cancel,
      one_mul]
    exact hσ i
  · intro h
    refine ⟨π'⁻¹ * π, fun k => ?_, ?_⟩
    · have := h () k
      rwa [ite_eq_left (show () = () from rfl), Pi.mul_apply, Pi.inv_apply, inv_inv] at this
    · funext k
      simp

/-- **Counting Weyl classes.** Let `lam₀` be injective and let `P` hold exactly for the forms
`cartanForm (lam₀ ∘ π)`. The forms satisfying `P` modulo Weyl conjugacy correspond to the right
cosets of the signature Weyl subgroup: the class of `cartanForm (lam₀ ∘ π)` goes to the coset
of `π⁻¹`. -/
def weylClassesEquiv (hn : 0 < n) {lam₀ : Fin n → ℂ} (hinj : Function.Injective lam₀)
    (P : (clozelCartan n →ₗ[ℝ] ℂ) → Prop)
    (hP : ∀ lam, P lam ↔ ∃ π : Equiv.Perm (Fin n), lam = cartanForm (lam₀ ∘ π)) :
    Quot (fun a b : {lam // P lam} =>
        (clozelNoncompactZero n).IsWeylConjugate (clozelCartan n) a b) ≃
      KottwitzReal.HarrisWeylQuotient () hn := by
  let perm : {lam // P lam} → Equiv.Perm (Fin n) := fun a => Classical.choose ((hP a).mp a.2)
  have hperm : ∀ a : {lam // P lam}, (a : clozelCartan n →ₗ[ℝ] ℂ) = cartanForm (lam₀ ∘ perm a) :=
    fun a => Classical.choose_spec ((hP a).mp a.2)
  have hrel : ∀ a b : {lam // P lam},
      (clozelNoncompactZero n).IsWeylConjugate (clozelCartan n) a b ↔
        QuotientGroup.rightRel (KottwitzReal.harrisSignatureWeylSubgroup () hn)
          (fun _ => (perm a)⁻¹) (fun _ => (perm b)⁻¹) := fun a b => by
    rw [hperm a, hperm b]
    exact isWeylConjugate_cartanForm_comp_iff hn hinj _ _
  let f : Quot (fun a b : {lam // P lam} =>
      (clozelNoncompactZero n).IsWeylConjugate (clozelCartan n) a b) →
      KottwitzReal.HarrisWeylQuotient () hn :=
    Quot.lift (fun a => Quotient.mk _ fun _ => (perm a)⁻¹)
      fun a b hab => Quotient.sound ((hrel a b).mp hab)
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro ⟨a⟩ ⟨b⟩ hab
    exact Quot.sound ((hrel a b).mpr (Quotient.exact hab))
  · rintro ⟨w⟩
    let π : Equiv.Perm (Fin n) := (w ())⁻¹
    let a : {lam // P lam} := ⟨cartanForm (lam₀ ∘ π), (hP _).mpr ⟨π, rfl⟩⟩
    refine ⟨Quot.mk _ a, ?_⟩
    have ha : perm a = π := (cartanForm_comp_perm_injective hinj (hperm a)).symm
    change Quotient.mk _ (fun _ => (perm a)⁻¹) = Quotient.mk _ w
    rw [ha, inv_inv]

/-! ## Regular Harish-Chandra parameters among the `cartanForm (lam₀ ∘ π)` -/

/-- `rhoCoeff` commutes with reindexing by a permutation. -/
theorem rhoCoeff_comp (μ : Fin n → ℂ) (π : Equiv.Perm (Fin n)) (j : Fin n) :
    rhoCoeff (μ ∘ π) j = rhoCoeff μ (π j) := by
  simp only [rhoCoeff, Function.comp_apply]
  rw [Equiv.sum_comp π (fun k => if (μ k).re < (μ (π j)).re then (1 : ℂ) else 0),
    Equiv.sum_comp π (fun k => if (μ (π j)).re < (μ k).re then (1 : ℂ) else 0)]

/-- For `μ` with strictly decreasing real parts, `rhoCoeff μ j = (n - 1)/2 - j`. -/
theorem rhoCoeff_of_strictAnti {μ : Fin n → ℂ} (h : StrictAnti fun j => (μ j).re) (j : Fin n) :
    rhoCoeff μ j = ((n : ℂ) - 1) / 2 - (j : ℕ) := by
  have h1 : (∑ k, if (μ k).re < (μ j).re then (1 : ℂ) else 0) = ((n - 1 - j : ℕ) : ℂ) := by
    rw [Finset.sum_boole, ← Fin.card_Ioi]
    congr 2
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioi]
    exact StrictAnti.lt_iff_gt h
  have h2 : (∑ k, if (μ j).re < (μ k).re then (1 : ℂ) else 0) = ((j : ℕ) : ℂ) := by
    rw [Finset.sum_boole, ← Fin.card_Iio]
    congr 2
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
    exact StrictAnti.lt_iff_gt h
  rw [rhoCoeff, h1, h2, Nat.cast_sub (by omega), Nat.cast_sub (by have := j.isLt; omega)]
  push_cast
  ring

/-- **Regular Harish-Chandra parameters among the `cartanForm (lam₀ ∘ π)`.** If the real parts of
`lam₀` are pairwise distinct, every `cartanForm (lam₀ ∘ π)` is regular, and it is a
Harish-Chandra parameter if and only if `lam₀ - rhoCoeff lam₀` has integer entries. -/
theorem isHarishChandraParameter_cartanForm_comp_iff {lam₀ : Fin n → ℂ}
    (hre : Function.Injective fun j => (lam₀ j).re) (π : Equiv.Perm (Fin n)) :
    (clozelNoncompactZero n).IsHarishChandraParameter (clozelCartan n) (cartanForm (lam₀ ∘ π)) ∧
        (clozelNoncompactZero n).IsRegularParameter (clozelCartan n) (cartanForm (lam₀ ∘ π)) ↔
      ∀ j, ∃ m : ℤ, lam₀ j - rhoCoeff lam₀ j = m := by
  have hreg : (clozelNoncompactZero n).IsRegularParameter (clozelCartan n)
      (cartanForm (lam₀ ∘ π)) :=
    (isRegularParameter_cartanForm_iff _).mpr fun p q hpq h => hpq (π.injective (hre h))
  rw [and_iff_left hreg, isHarishChandraParameter_cartanForm_iff hreg]
  simp only [Function.comp_apply, rhoCoeff_comp]
  exact ⟨fun h j => by simpa using h (π.symm j), fun h j => h (π j)⟩

end Langlands.RealReductive
