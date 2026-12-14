import Langlands.Representation.RealReductive.ZuckermanCyclicPairing
import Langlands.Representation.RealReductive.ZuckermanMultiplicityWeights

/-! # Positive subspaces for compact multiplicity coefficients -/

noncomputable section
set_option autoImplicit false

namespace Langlands.RealReductive.Zuckerman

open Langlands.Archimedean HarishChandraPair MeasureTheory RealReductiveGroup
open Langlands.Algebra.HarishChandra Module FiniteVectors

attribute [local instance] maximalCompactMeasurableSpace maximalCompactBorelSpace
attribute [local instance 100] LieRing.ofAssociativeRing

section Linear

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The diagonal is positive on a subspace of dimension at least half the
ambient dimension plus half the given integer. -/
def PositiveBound (Q : V → ℝ) (n : ℤ) : Prop :=
  ∃ U : Submodule ℂ V, (∀ x ∈ U, x ≠ 0 → 0 < Q x) ∧ n ≤ 2 * (finrank ℂ U : ℤ) - finrank ℂ V

theorem positiveBound_of_coordinates {J : Type*} [Fintype J] {W : J → Type*}
    [∀ j, AddCommGroup (W j)] [∀ j, Module ℂ (W j)] [∀ j, FiniteDimensional ℂ (W j)]
    (Q : V → ℝ) (e : V ≃ₗ[ℂ] (∀ j, W j)) (U : ∀ j, Submodule ℂ (W j)) (n : J → ℤ)
    (hd : ∀ j, n j ≤ 2 * (finrank ℂ (U j) : ℤ) - finrank ℂ (W j))
    (hp : ∀ x, (∀ j, e x j ∈ U j) → x ≠ 0 → 0 < Q x) :
    PositiveBound Q (∑ j, n j) := by
  let T : (∀ j, U j) →ₗ[ℂ] V := e.symm.toLinearMap.comp (LinearMap.pi fun j =>
    (U j).subtype.comp (LinearMap.proj j))
  have he (y : ∀ j, U j) (j : J) : e (T y) j = (y j).val := by
    change e (e.symm _) j = _
    rw [LinearEquiv.apply_symm_apply]
    rfl
  have hi : Function.Injective T := by
    intro x y h
    funext j
    exact Subtype.ext (by rw [← he, ← he, h])
  refine ⟨LinearMap.range T, ?_, ?_⟩
  · rintro _ ⟨y, rfl⟩
    exact hp _ (fun j => (he y j).symm ▸ (y j).property)
  · rw [← (LinearEquiv.ofInjective T hi).finrank_eq, e.finrank_eq, finrank_pi_fintype,
      finrank_pi_fintype, Nat.cast_sum, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun j _ => hd j

theorem positive_on_orthogonal_sum {I : Type*} (B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ)
    (U : I → Submodule ℂ V)
    (ho : ∀ i j, i ≠ j → ∀ x ∈ U i, ∀ y ∈ U j, B x y = 0)
    (hp : ∀ i, ∀ x ∈ U i, x ≠ 0 → 0 < (B x x).re)
    (x : V) (hx : x ∈ ⨆ i, U i) (hn : x ≠ 0) : 0 < (B x x).re := by
  classical
  obtain ⟨f, hf, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp U x).mp hx
  have hne : f.support.Nonempty := by
    by_contra he
    exact hn (by simp [Finsupp.sum, Finset.not_nonempty_iff_eq_empty.mp he])
  have he : B (∑ i ∈ f.support, f i) (∑ j ∈ f.support, f j) = ∑ i ∈ f.support, B (f i) (f i) := by
    rw [map_sum B, LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro i hi
    rw [map_sum, Finset.sum_eq_single_of_mem i hi]
    exact fun j _ hj => ho i j (Ne.symm hj) _ (hf i) _ (hf j)
  unfold Finsupp.sum
  rw [he, Complex.re_sum]
  exact Finset.sum_pos (fun i hi => hp _ _ (hf i) (Finsupp.mem_support_iff.mp hi)) hne

end Linear

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {V : Type w} [AddCommGroup V] [Module ℂ V] (B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ)
  (E : ModuleRep.{v,u,u} R.compactPair) [FiniteDimensional ℂ E.Space]
  (e : E.Space) (he : orbitSpan E.groupAction e = ⊤)

include he in
theorem haarForm_coeff_pos (p : E.Space →ₗ[ℂ] V) (hp : p ≠ 0)
    (h : ∀ x, p x ≠ 0 → 0 < (B (p x) (p x)).re) :
    0 < (haarForm R B (coeff E p e) (coeff E p e)).re := by
  obtain ⟨k, hk⟩ : ∃ k, p (E.groupAction k e) ≠ 0 := by
    by_contra! hzero
    have ht : orbitSpan E.groupAction e ≤ LinearMap.ker p :=
      Submodule.span_le.mpr (by rintro _ ⟨k, rfl⟩; exact hzero k)
    exact hp (LinearMap.ker_eq_top.mp (top_unique (he ▸ ht)))
  rw [haarForm_apply, ← RCLike.re_eq_complex_re, ← integral_re (integrable_pair B _ _)]
  apply integral_pos_of_integrable_nonneg_nonzero (x := k)
  · exact Complex.continuous_re.comp (continuous_pair B (coeff E p e) (coeff E p e))
  · exact (integrable_pair B _ _).re
  · intro l
    by_cases hl : p (E.groupAction l e) = 0
    · change 0 ≤ (B (p (E.groupAction l e)) (p (E.groupAction l e))).re
      simp [hl]
    exact (h _ hl).le
  · exact (h _ hk).ne'

variable {J : Type*} [Fintype J] (d : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V)
  (s : LieSubalgebra ℂ R.kAlgebra) (b : Basis J ℂ E.Space) (β : J → s →ₗ[ℂ] ℂ)
  (hb : ∀ j (X : s), E.lieAction (X : R.kAlgebra) (b j) = β j X • b j)

include he hb in
/-- A signed dimension bound on each coefficient weight space transfers to the
linear-map coefficients by summing over the weights of the compact module. -/
theorem positiveBound_homWeight
    (hfin : ∀ χ : s →ₗ[ℂ] ℂ, FiniteDimensional ℂ (lieHomWeightSpace (d.comp R.kAlgebra.incl) χ))
    (ho : ∀ χ ψ : s →ₗ[ℂ] ℂ, χ ≠ ψ → ∀ x ∈ lieHomWeightSpace (d.comp R.kAlgebra.incl) χ,
      ∀ y ∈ lieHomWeightSpace (d.comp R.kAlgebra.incl) ψ, B x y = 0)
    (n : (s →ₗ[ℂ] ℂ) → ℤ)
    (hp : ∀ χ, PositiveBound (fun x : lieHomWeightSpace (d.comp R.kAlgebra.incl) χ =>
      (B x.val x.val).re) (n χ)) (χ : s →ₗ[ℂ] ℂ) :
    PositiveBound (fun p : lieHomWeightSpace (homAction d E) χ =>
      (haarForm R B (coeff E p.val e) (coeff E p.val e)).re) (∑ j, n (χ + β j)) := by
  classical
  choose U hU hdim using hp
  let D := d.comp R.kAlgebra.incl
  let W (ψ : s →ₗ[ℂ] ℂ) := (U ψ).map (lieHomWeightSpace D ψ).subtype
  have hw (ψ : s →ₗ[ℂ] ℂ) : W ψ ≤ lieHomWeightSpace D ψ := by
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  have hwpos (ψ : s →ₗ[ℂ] ℂ) : ∀ x ∈ W ψ, x ≠ 0 → 0 < (B x x).re := by
    rintro _ ⟨x, hx, rfl⟩ hn
    exact hU ψ x hx (fun h => hn (by rw [h, map_zero]))
  let (j : J) : FiniteDimensional ℂ (lieHomWeightSpace D (χ + β j)) := hfin _
  refine positiveBound_of_coordinates _ (homWeightEquiv D E.lieAction s b β hb χ)
    (fun j => U (χ + β j)) _ (fun j => hdim _) ?_
  intro p hmem hn
  refine haarForm_coeff_pos B E e he p.val (fun h => hn (Subtype.ext h)) ?_
  intro x hx
  apply positive_on_orthogonal_sum B W (fun i j hij u hu v hv =>
    ho i j hij u (hw i hu) v (hw j hv)) hwpos _ _ hx
  have hm (j : J) : p.val (b j) ∈ ⨆ ψ, W ψ :=
    (le_iSup W (χ + β j)) ⟨_, hmem j, rfl⟩
  rw [← b.sum_repr x, map_sum]
  exact Submodule.sum_mem _ (fun j _ => by rw [map_smul]; exact Submodule.smul_mem _ _ (hm j))

end Langlands.RealReductive.Zuckerman
