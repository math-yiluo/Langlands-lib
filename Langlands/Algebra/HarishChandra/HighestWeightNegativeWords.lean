import Langlands.Representation.Archimedean.HighestWeightCyclicIntertwiner
import Mathlib.Data.Set.Finite.List

/-! # Negative PBW words in a cyclic highest-weight module -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Archimedean

open Langlands.Algebra.UniversalEnveloping SpecialLinearWeights

attribute [local instance 100] LieRing.ofAssociativeRing

variable {L V : Type*} [LieRing L] [LieAlgebra ℂ L] [AddCommGroup V] [Module ℂ V]
variable {n : ℕ} (b : Module.Basis (Fin n) ℂ L)
variable (d : L →ₗ⁅ℂ⁆ Module.End ℂ V) (x : V)

/-- The value of a basis word acting by the enveloping action on a vector. -/
def basisWordVector (l : List (Fin n)) : V :=
  UniversalEnvelopingAlgebra.lift ℂ d (basisWord b l) x

@[simp] theorem basisWordVector_nil : basisWordVector b d x [] = x := by
  simp [basisWordVector]

@[simp] theorem basisWordVector_cons (i : Fin n) (l : List (Fin n)) :
    basisWordVector b d x (i :: l) = d (b i) (basisWordVector b d x l) := by
  simp [basisWordVector, Module.End.mul_apply]

/-- The weight of a basis word is the sum of the initial weight and the grades
of its letters. This statement can be applied to each Cartan operator. -/
theorem basisWordVector_eigen (H : L) (c : ℂ) (hx : d H x = c • x)
    (grade : Fin n → ℂ) (hbracket : ∀ i, ⁅H, b i⁆ = grade i • b i) (l : List (Fin n)) :
    d H (basisWordVector b d x l) = (c + (l.map grade).sum) • basisWordVector b d x l := by
  induction l with
  | nil => simpa
  | cons i l ih =>
    have hrel : d H * d (b i) - d (b i) * d H = grade i • d (b i) := by
      rw [map_lie_eq, hbracket, map_smul]
    simpa only [basisWordVector_cons, List.map_cons, List.sum_cons, add_assoc,
      add_comm (grade i) (l.map grade).sum] using
      (eigen_shift hrel ih)

private theorem basisWordVector_mem_line (grade : Fin n → ℝ)
    (hline : ∀ i, 0 ≤ grade i → d (b i) x ∈ ℂ ∙ x) (l : List (Fin n))
    (hl : ∀ i ∈ l, 0 ≤ grade i) : basisWordVector b d x l ∈ ℂ ∙ x := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (ih fun j hj => hl j (List.mem_cons_of_mem _ hj))
    rw [basisWordVector_cons, ← ha, map_smul]
    exact (ℂ ∙ x).smul_mem a (hline i (hl i (List.mem_cons_self ..)))

private theorem basisWordVector_sorted_eq_smul_negative (grade : Fin n → ℝ)
    (hgrade : Monotone grade) (hline : ∀ i, 0 ≤ grade i → d (b i) x ∈ ℂ ∙ x)
    (l : List (Fin n)) (hl : l.Pairwise (· ≤ ·)) :
    ∃ (l' : List (Fin n)), (∀ i ∈ l', grade i < 0) ∧
      ∃ a : ℂ, basisWordVector b d x l = a • basisWordVector b d x l' := by
  induction l with
  | nil => exact ⟨[], by simp, 1, (one_smul ℂ _).symm⟩
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.pairwise_cons.mp hl
    by_cases h : grade i < 0
    · obtain ⟨l', hneg, a, ha⟩ := ih hl
      refine ⟨i :: l', ?_, a, ?_⟩
      · intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · exact h
        · exact hneg j hj
      · rw [basisWordVector_cons, ha, map_smul, basisWordVector_cons]
    · have hnonneg (j : Fin n) (hj : j ∈ i :: l) : 0 ≤ grade j := by
        rcases List.mem_cons.mp hj with rfl | hj
        · exact le_of_not_gt h
        · exact (le_of_not_gt h).trans (hgrade (hi j hj))
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp
        (basisWordVector_mem_line b d x grade hline (i :: l) hnonneg)
      exact ⟨[], by simp, a, by simpa using ha.symm⟩

/-- Ordered PBW and preservation of the highest line by the generators of
nonnegative grade show that negative words span the cyclic module. -/
theorem cyclicLieSubmodule_eq_span_negativeWords (grade : Fin n → ℝ)
    (hgrade : Monotone grade) (hline : ∀ i, 0 ≤ grade i → d (b i) x ∈ ℂ ∙ x) :
    cyclicLieSubmodule d x = Submodule.span ℂ (Set.range
      fun l : {l : List (Fin n) // ∀ i ∈ l, grade i < 0} => basisWordVector b d x l.1) := by
  let S := Submodule.span ℂ (Set.range
    fun l : {l : List (Fin n) // ∀ i ∈ l, grade i < 0} => basisWordVector b d x l.1)
  let φ : UniversalEnvelopingAlgebra ℂ L →ₗ[ℂ] V :=
    (LinearMap.applyₗ x).comp (UniversalEnvelopingAlgebra.lift ℂ d).toLinearMap
  apply le_antisymm
  · have hspan : Submodule.span ℂ (Set.range (orderedPBWMonomial b)) ≤ S.comap φ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨e, rfl⟩
      change φ (orderedPBWMonomial b e) ∈ S
      rw [← exponentWord_product b e]
      change basisWordVector b d x (exponentWord e) ∈ S
      obtain ⟨l, hl, a, ha⟩ := basisWordVector_sorted_eq_smul_negative b d x grade hgrade hline
        (exponentWord e) (exponentWord_pairwise e)
      rw [ha]
      apply S.smul_mem a
      exact Submodule.subset_span ⟨⟨l, hl⟩, rfl⟩
    rintro _ ⟨z, rfl⟩
    exact hspan ((orderedPBWMonomial_span b).symm ▸ Submodule.mem_top)
  · apply Submodule.span_le.mpr
    rintro _ ⟨l, rfl⟩
    exact ⟨basisWord b l.1, rfl⟩

/-- A bound below on the real parts of the grading eigenvalues makes a cyclic
highest-weight module finite-dimensional. Each negative letter decreases the
grade by a fixed positive amount, and only finitely many short words remain. -/
theorem finiteDimensional_of_cyclic_highestWeight_of_bounded
    (H : L) (c : ℂ) (hx : d H x = c • x)
    (grade : Fin n → ℝ) (hgrade : Monotone grade)
    (hbracket : ∀ i, ⁅H, b i⁆ = (grade i : ℂ) • b i)
    (hline : ∀ i, 0 ≤ grade i → d (b i) x ∈ ℂ ∙ x)
    (hcyc : cyclicLieSubmodule d x = ⊤)
    (B : ℝ) (hbound : ∀ μ, (d H).eigenspace μ ≠ ⊥ → B ≤ μ.re) :
    FiniteDimensional ℂ V := by
  classical
  let grades := insert (1 : ℝ) ((Finset.univ.filter fun i => grade i < 0).image fun i => -grade i)
  have hgrades : grades.Nonempty := Finset.insert_nonempty _ _
  let δ := grades.min' hgrades
  have hδ : 0 < δ := by
    have hmem : δ ∈ grades := Finset.min'_mem _ _
    rcases Finset.mem_insert.mp hmem with he | he
    · rw [he]
      exact zero_lt_one
    · obtain ⟨i, hi, he⟩ := Finset.mem_image.mp he
      rw [← he]
      exact neg_pos.mpr (Finset.mem_filter.mp hi).2
  have hstep (i : Fin n) (hi : grade i < 0) : grade i ≤ -δ := by
    have he : -grade i ∈ grades :=
      Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩)
    linarith [Finset.min'_le grades _ he]
  have hsum (l : List (Fin n)) (hl : ∀ i ∈ l, grade i < 0) :
      ((l.map fun i => (grade i : ℂ)).sum).re ≤ -(l.length : ℝ) * δ := by
    induction l with
    | nil => simp
    | cons i l ih =>
      have hi := hstep i (hl i (List.mem_cons_self ..))
      have ht := ih (fun j hj => hl j (List.mem_cons_of_mem _ hj))
      simp only [List.map_cons, List.sum_cons, Complex.add_re, Complex.ofReal_re, List.length_cons,
        Nat.cast_succ, neg_add, add_mul, neg_one_mul]
      linarith
  obtain ⟨N, hN⟩ := exists_nat_gt ((c.re - B) / δ)
  let S := (basisWordVector b d x) '' {l : List (Fin n) | l.length ≤ N}
  have hS : S.Finite := (List.finite_length_le (Fin n) N).image _
  have hle : cyclicLieSubmodule d x ≤ Submodule.span ℂ S := by
    rw [cyclicLieSubmodule_eq_span_negativeWords b d x grade hgrade hline]
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨l, hl⟩, rfl⟩
    change basisWordVector b d x l ∈ Submodule.span ℂ S
    by_cases hz : basisWordVector b d x l = 0
    · rw [hz]
      exact Submodule.zero_mem _
    · let μ := c + (l.map fun i => (grade i : ℂ)).sum
      have he := basisWordVector_eigen b d x H c hx (fun i => (grade i : ℂ)) hbracket l
      have hμ : (d H).eigenspace μ ≠ ⊥ :=
        (Submodule.ne_bot_iff _).mpr ⟨_, Module.End.mem_eigenspace_iff.mpr he, hz⟩
      have hb := hbound μ hμ
      have hsum := hsum l hl
      have hlt : (l.length : ℝ) < N := by
        change B ≤ (c + (l.map fun i => (grade i : ℂ)).sum).re at hb
        rw [Complex.add_re] at hb
        have hN := (div_lt_iff₀ hδ).mp hN
        by_contra! h
        have hmul := mul_le_mul_of_nonneg_right h hδ.le
        linarith
      exact Submodule.subset_span ⟨l, (Nat.cast_lt.mp hlt).le, rfl⟩
  have := FiniteDimensional.span_of_finite (K := ℂ) hS
  have : FiniteDimensional ℂ (⊤ : Submodule ℂ V) := Submodule.finiteDimensional_of_le (hcyc ▸ hle)
  exact FiniteDimensional.of_surjective Submodule.topEquiv.toLinearMap Submodule.topEquiv.surjective

end Langlands.Archimedean
