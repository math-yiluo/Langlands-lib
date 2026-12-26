import Langlands.Stabilization.Local.WeightedCharacters.InvariantDescent
import Langlands.Stabilization.Local.WeightedCharacters.LeviTriangleProof
import Langlands.Stabilization.Local.WeightedCharacters.CompactComparisonProof

/-! # Invariantization and descent along a height fibre -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Local.WeightedCharacters

open Endoscopy.SimultaneousTransfer LeviTriangle MeasureTheory Classical Finset

universe u v w x r

variable {Λ : Type w} [SemilatticeSup Λ] [Fintype Λ] {A : Λ → Tests.{u,v}}
    {E : Type x} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {V : Λ → Submodule ℝ E} {D : ConstantTerms A} {C : CompactSystem A}

/-- The recursion VIII.1.5(1) is the expansion with the diagonal term
included: the diagonal map is the orbital projection and the maps outside
the order vanish. -/
private theorem recursion_iff_expansion {φ : ∀ g, (A g).Test →ₗ[ℂ] ℂ} {T : CompactSystem.Row A ℂ} :
    C.Recursion φ T ↔ C.Expansion φ T := by
  have hsplit : ∀ g f, ∑ l, T l (C.cφ l g f) =
      T g ((A g).classOf f) + ∑ l ∈ univ.filter (· < g), T l (C.cφ l g f) := by
    intro g f
    rw [← sum_filter_add_sum_filter_not univ (· < g), add_comm]
    congr 1
    rw [sum_eq_single g]
    · rw [C.diag]
    · intro l hl hne
      have hle : ¬ l ≤ g := fun hle => (mem_filter.mp hl).2 (lt_of_le_of_ne hle hne)
      rw [C.off l g hle, LinearMap.zero_apply, map_zero]
    · intro hg
      exact absurd (mem_filter.mpr ⟨mem_univ g, lt_irrefl g⟩) hg
  constructor
  · intro h g f
    rw [hsplit g f, h g f, sub_add_cancel]
  · intro h g f
    rw [h g f, hsplit g f, add_sub_cancel_right]

namespace ConstantTerms

private theorem split_apply (hs : D.Splitting V C) (I : CompactSystem.Row A ℂ)
    (m g k p : Λ) (f : (A g).Test) :
    (d V p m k : ℂ) * I k (D.orbital p k (C.cφ p g f)) =
      ∑ l, ((d V p m k * dAbove V k g p l : ℝ) : ℂ) * I k (C.cφ k l (D.test g l f)) := by
  by_cases hp : p ≤ g
  · by_cases hk : k ≤ p
    · rw [hs g p k hk hp, map_sum, Finset.mul_sum]
      simp only [map_smul, smul_eq_mul, Complex.ofReal_mul, mul_assoc]
    · have h : m ⊔ k ≠ p := fun e => hk (e ▸ le_sup_right)
      simp [d, h]
  · have h : ∀ l, p ⊔ l ≠ g := fun l e => hp (e ▸ le_sup_left)
    simp [C.off p g hp, dAbove, h]

/-- Sum over the intermediate Levi before summing the lower characters. -/
private theorem split_sum (hV : ∀ i j, V (i ⊔ j) = V i ⊔ V j) (hs : D.Splitting V C)
    (I : CompactSystem.Row A ℂ) (m g k : Λ) (f : (A g).Test) :
    (∑ p, (d V p m k : ℂ) * I k (D.orbital p k (C.cφ p g f))) =
      ∑ l, (d V g m l : ℂ) * I k (C.cφ k l (D.test g l f)) := by
  simp_rw [split_apply hs]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [← sum_mul, ← Complex.ofReal_sum, (leviTriangle V hV g m k l).2]
  by_cases hk : k ≤ l
  · rw [ite_eq_left hk]
  · simp [C.off k l hk]

/-- The constant-term expressions on classes satisfy the induced recursion. -/
theorem descent_recursion (hV : ∀ i j, V (i ⊔ j) = V i ⊔ V j) (hs : D.Splitting V C)
    (m : Λ) {J : ∀ g, (A g).Test →ₗ[ℂ] ℂ} {I : CompactSystem.Row A ℂ}
    (hr : C.Recursion J I) : C.Recursion (D.onTests V m J) (D.onClasses V m I) := by
  apply recursion_iff_expansion.mpr
  have hex := recursion_iff_expansion.mp hr
  unfold CompactSystem.Expansion at hex
  intro g f
  simp only [onTests, onClasses, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    smul_eq_mul, hex, Finset.mul_sum]
  rw [sum_comm]
  symm
  rw [sum_comm]
  exact sum_congr rfl fun k _ => split_sum hV hs I m g k f

end ConstantTerms

variable {Y : Type r} [MeasurableSpace Y] {μ : Measure Y}

omit [SemilatticeSup Λ] in
private theorem integrate_sum (c : Λ → ℝ) (F : Λ → Y → ℂ)
    (h : ∀ l, c l ≠ 0 → Integrable (F l) μ) :
    Integrable (fun y => ∑ l, (c l : ℂ) * F l y) μ ∧
      (∫ y, ∑ l, (c l : ℂ) * F l y ∂μ) = ∑ l, (c l : ℂ) * ∫ y, F l y ∂μ := by
  have hi : ∀ l ∈ (univ : Finset Λ), Integrable (fun y => (c l : ℂ) * F l y) μ := by
    intro l _
    by_cases hl : c l = 0
    · simp [hl]
    · exact (h l hl).const_mul _
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi]
  simp_rw [integral_const_mul]

private theorem integrate_recursion (J : Y → ∀ g, (A g).Test →ₗ[ℂ] ℂ)
    (I : Y → CompactSystem.Row A ℂ) {Jind : ∀ g, (A g).Test →ₗ[ℂ] ℂ}
    {Iind : CompactSystem.Row A ℂ} (hr : ∀ y, C.Recursion (J y) (I y))
    (hr' : C.Recursion Jind Iind)
    (hj : ∀ g f, Integrable (fun y => J y g f) μ ∧ (∫ y, J y g f ∂μ) = Jind g f)
    (hi : ∀ g q, Integrable (fun y => I y g q) μ) :
    ∀ g q, Iind g q = ∫ y, I y g q ∂μ := by
  intro g
  induction g using WellFoundedLT.induction with
  | ind g ih =>
    intro q
    obtain ⟨f, rfl⟩ := (A g).kernel.mkQ_surjective q
    change Iind g ((A g).classOf f) = ∫ y, I y g ((A g).classOf f) ∂μ
    have hl : ∀ l ∈ univ.filter (· < g), Integrable (fun y => I y l (C.cφ l g f)) μ :=
      fun l _ => hi l _
    rw [hr' g f]
    simp_rw [show ∀ y, I y g ((A g).classOf f) = _ from fun y => hr y g f]
    rw [integral_sub (hj g f).1 (integrable_finsetSum _ hl), (hj g f).2, integral_finsetSum _ hl]
    congr 1
    exact sum_congr rfl fun l h => ih l (mem_filter.mp h).2 _

theorem invariantDescent : InvariantDescentStatement.{u, v, w, x, r} := by
  intro Λ _ _ A E _ _ _ V m D C hV hs
  constructor
  · intro J I hr
    have h := ConstantTerms.descent_recursion hV hs m hr
    exact ⟨h, (eq_compactTheta h).symm⟩
  intro Y _ μ J I Jind Iind hr hr' hi hj
  have hT (g : Λ) (f : (A g).Test) :
      Integrable (fun y => D.onTests V m (J y) g f) μ ∧
      (∫ y, D.onTests V m (J y) g f ∂μ) = Jind g f := by
    rw [hj]
    simp only [ConstantTerms.onTests, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, smul_eq_mul]
    exact integrate_sum (d V g m) (fun l y => J y l (D.test g l f)) fun l h => (hi g l h).1 f
  have hQ (g : Λ) (q : (A g).Q) :
      Integrable (fun y => D.onClasses V m (I y) g q) μ ∧
      (∫ y, D.onClasses V m (I y) g q ∂μ) =
        ∑ l, (d V g m l : ℂ) * ∫ y, I y l (D.orbital g l q) ∂μ := by
    simp only [ConstantTerms.onClasses, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, smul_eq_mul]
    exact integrate_sum (d V g m) (fun l y => I y l (D.orbital g l q)) fun l h => (hi g l h).2 q
  intro g q
  exact (integrate_recursion (fun y => D.onTests V m (J y)) (fun y => D.onClasses V m (I y))
    (fun y => ConstantTerms.descent_recursion hV hs m (hr y)) hr' hT
    (fun l x => (hQ l x).1) g q).trans (hQ g q).2

end Langlands.Stabilization.Local.WeightedCharacters
