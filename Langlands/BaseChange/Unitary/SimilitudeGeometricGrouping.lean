import Langlands.BaseChange.Unitary.SimilitudeRationalClasses
import Langlands.TraceFormula.SimpleTraceGeometricExpansionSum

/-! # Grouping geometric terms by rational lifts -/

noncomputable section

open MeasureTheory Langlands.TraceFormula Langlands.QuotientIntegration
open scoped Classical ENNReal

namespace Langlands.BaseChange.Unitary

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

set_option autoImplicit false
set_option maxHeartbeats 600000

variable {X : Type} [Group X] {Γ : Subgroup X} {θ : X →* X} {f : X → ℂ}
  (r : ContributingTwistedClasses Γ θ f)

local notation "y[" i "]" => (r.representative i : X)

private theorem top_of_rational {x y : X} (h : IsTwistedConjugate Γ θ x y) :
    IsTwistedConjugate ⊤ θ x y := by
  obtain ⟨z, _, hz⟩ := h
  exact ⟨z, Subgroup.mem_top _, hz⟩

/-- Over an orbit meeting the nonzero locus the contributing representatives
in that orbit are in bijection with all its rational lifts. -/
def contributingLiftsEquiv (x : X) (hx : ∃ t, f (twistedConj θ t x) ≠ 0) :
    {i // IsTwistedConjugate ⊤ θ x y[i]} ≃ SimilitudeRationalLifts Γ θ x := by
  let q : {i // IsTwistedConjugate ⊤ θ x y[i]} → SimilitudeRationalLifts Γ θ x :=
    fun i => Quotient.mk _ ⟨y[i.val], (r.representative i.val).property, i.property⟩
  refine Equiv.ofBijective q ⟨?_, ?_⟩
  · intro i j h
    exact Subtype.ext (r.distinct _ _ (Quotient.exact h))
  · intro z
    induction z using Quotient.inductionOn with
    | h z =>
      obtain ⟨t, ht⟩ := hx
      obtain ⟨u, _, hu⟩ := z.property.2
      change twistedConj θ u x = z.val at hu
      have hz : f (twistedConj θ (u⁻¹ * t) z.val) ≠ 0 := by
        rw [← hu, twistedConj_mul, mul_inv_cancel_left]
        exact ht
      obtain ⟨i, hi⟩ := r.covers ⟨z.val, z.property.1⟩ ⟨_, hz⟩
      exact ⟨⟨i, z.property.2.trans (top_of_rational hi).symm⟩, Quotient.sound hi⟩

variable [TopologicalSpace X] [IsTopologicalGroup X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} {p : X → Prop} (a : SimilitudeStableOrbitalSum θ μ f p)

local notation "x[" j "]" => a.support.point j
local notation "O[" x "]" => a.measures.value f x

private theorem support_contributes (j : Fin a.support.count) :
    ∃ t, f (twistedConj θ t x[j]) ≠ 0 := by
  by_contra! h
  apply (a.support.mem_fibre j).2
  unfold SimilitudeLocalOrbitalMeasures.value twistedOrbitalIntegral
  rw [twistedOrbitFunction_eq_zero θ _ (φ := f) h]
  exact integral_zero _ _

/-- Group trace terms by the finite support of the stable orbital sum. -/
theorem sum_geometricTerms_eq_sum_lifts
    (m : ∀ i, TwistedGeometricMeasures Γ θ y[i] μ) (V : ℝ≥0∞)
    (hp : ∀ {x y}, p x → IsTwistedConjugate ⊤ θ x y → p y)
    (hm : ∀ i, p y[i] → (m i).orbital = a.measures.quotient y[i] ∧
      (m i).rational Set.univ = V) :
    (∑ i, if p y[i] then (m i).term f else 0) =
      ∑ j, (Nat.card (SimilitudeRationalLifts Γ θ x[j]) : ℂ) * (V.toReal * O[x[j]]) := by
  let w (i : Fin r.count) (j : Fin a.support.count) : ℂ :=
    if IsTwistedConjugate ⊤ θ x[j] y[i] then V.toReal * O[x[j]] else 0
  trans ∑ i, ∑ j, w i j
  · apply Finset.sum_congr rfl
    intro i _
    by_cases h : p y[i] ∧ O[y[i]] ≠ 0
    · obtain ⟨j, hj⟩ := a.support.covers _ h
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _), ite_eq_left h.1]
      · rw [TwistedGeometricMeasures.term, (hm i h.1).1, (hm i h.1).2]
        unfold w
        rw [ite_eq_left hj, a.invariant _ _ (a.support.mem_fibre j).1 h.1 hj]
        rfl
      · intro k _ hkj
        exact ite_eq_right fun hk => hkj (a.support.distinct k j (hk.trans hj.symm))
    · have hzero : (∑ j, w i j) = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        apply ite_eq_right
        intro hj
        have hy := hp (a.support.mem_fibre j).1 hj
        exact h ⟨hy, (a.invariant _ _ (a.support.mem_fibre j).1 hy hj) ▸
          (a.support.mem_fibre j).2⟩
      rw [hzero]
      split_ifs with hi
      · rw [TwistedGeometricMeasures.term, (hm i hi).1]
        exact mul_eq_zero_of_right _ (Classical.byContradiction fun h' => h ⟨hi, h'⟩)
      · rfl
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    have he := contributingLiftsEquiv r x[j] (support_contributes a j)
    rw [← Nat.card_congr he, Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp only [w, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

local notation "C" => Quotient (similitudeTwistedClassSetoid ⊤ θ p)

/-- A permutation of adelic classes preserving orbital values induces a
permutation of the finite support, even if the full fibre is infinite. -/
theorem SimilitudeStableOrbitalSum.supportPerm (e : C ≃ C)
    (he : ∀ x (hx : p x), ∃ (y : X) (hy : p y), e (Quotient.mk _ ⟨x, hx⟩) = Quotient.mk _ ⟨y, hy⟩ ∧
      O[x] = O[y]) :
    ∃ σ : Equiv.Perm (Fin a.support.count), ∀ i,
      e (Quotient.mk _ ⟨x[i], (a.support.mem_fibre i).1⟩) =
        Quotient.mk _ ⟨x[σ i], (a.support.mem_fibre (σ i)).1⟩ ∧ O[x[i]] = O[x[σ i]] := by
  let q : Fin a.support.count → C := fun i => Quotient.mk _ ⟨x[i], (a.support.mem_fibre i).1⟩
  have hq : Function.Injective q := fun i j h => a.support.distinct i j (Quotient.exact h)
  have hex : ∀ i, ∃ j, e (q i) = q j ∧ O[x[i]] = O[x[j]] := by
    intro i
    obtain ⟨y, hy, h, hval⟩ := he x[i] (a.support.mem_fibre i).1
    obtain ⟨j, hj⟩ := a.support.covers y ⟨hy, hval ▸ (a.support.mem_fibre i).2⟩
    exact ⟨j, h.trans (Quotient.sound hj.symm),
      hval.trans (a.invariant y x[j] hy (a.support.mem_fibre j).1 hj.symm)⟩
  choose σ hσ using hex
  have hinj : Function.Injective σ := by
    intro i j h
    apply hq
    apply e.injective
    rw [(hσ i).1, (hσ j).1, h]
  exact ⟨Equiv.ofBijective σ ((Finite.injective_iff_bijective).mp hinj), hσ⟩

/-- Average the indicator of the trivial obstruction over all translations. -/
theorem sum_obstruction_average {I A : Type} [Fintype I] [Group A] [Fintype A]
    (w : I → ℂ) (o : I → A)
    (h : ∀ b : A, ∃ σ : Equiv.Perm I, ∀ i, o (σ i) = b * o i ∧ w (σ i) = w i) :
    (∑ i, if o i = 1 then w i else 0) = (∑ i, w i) / (Nat.card A : ℂ) := by
  rw [Nat.card_eq_fintype_card, eq_div_iff (by exact_mod_cast Fintype.card_ne_zero (α := A))]
  calc
    _ = ∑ _b : A, ∑ i, if o i = 1 then w i else 0 := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_comm]
    _ = ∑ b : A, ∑ i, if b * o i = 1 then w i else 0 := by
      apply Finset.sum_congr rfl
      intro b _
      obtain ⟨σ, hσ⟩ := h b
      rw [← Equiv.sum_comp σ (fun i => if o i = 1 then w i else 0)]
      simp only [(hσ _).1, (hσ _).2]
    _ = _ := by
      rw [Finset.sum_comm]
      simp [mul_eq_one_iff_eq_inv]

/-- Common volume and a translated obstruction give the geometric weight. -/
theorem sum_geometricTerms_of_obstruction
    (m : ∀ i, TwistedGeometricMeasures Γ θ y[i] μ) (V : ℝ≥0∞)
    (hp : ∀ {x y}, p x → IsTwistedConjugate ⊤ θ x y → p y)
    (hm : ∀ i, p y[i] → (m i).orbital = a.measures.quotient y[i] ∧
      (m i).rational Set.univ = V)
    {A : Type} [Group A] [Finite A] (o : C → A) (d : ℕ)
    (hl : ∀ x (hx : p x), Nonempty (SimilitudeRationalLifts Γ θ x ≃
      Fin (if o (Quotient.mk _ ⟨x, hx⟩) = 1 then d else 0)))
    (hv : ∀ b : A, ∃ e : C ≃ C, (∀ c, o (e c) = b * o c) ∧
      ∀ x (hx : p x), ∃ (y : X) (hy : p y), e (Quotient.mk _ ⟨x, hx⟩) = Quotient.mk _ ⟨y, hy⟩ ∧
        O[x] = O[y]) :
    (∑ i, if p y[i] then (m i).term f else 0) =
      ((d : ℂ) * V.toReal / (Nat.card A : ℂ)) * a.value := by
  let := Fintype.ofFinite A
  let q : Fin a.support.count → C := fun i => Quotient.mk _ ⟨x[i], (a.support.mem_fibre i).1⟩
  have havg : (∑ i, if o (q i) = 1 then O[x[i]] else 0) = a.value / (Nat.card A : ℂ) := by
    apply sum_obstruction_average (fun i => O[x[i]]) (fun i => o (q i))
    intro b
    obtain ⟨e, he, hv'⟩ := hv b
    obtain ⟨σ, hσ⟩ := a.supportPerm e hv'
    refine ⟨σ, fun i => ⟨?_, (hσ i).2.symm⟩⟩
    exact (congrArg o (hσ i).1.symm).trans (he (q i))
  rw [sum_geometricTerms_eq_sum_lifts r a m V hp hm, div_mul_eq_mul_div, mul_div_assoc,
    ← havg, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨e⟩ := hl x[i] (a.support.mem_fibre i).1
  rw [Nat.card_congr e, Nat.card_fin]
  unfold q
  split <;> simp [mul_assoc]

end Langlands.BaseChange.Unitary
