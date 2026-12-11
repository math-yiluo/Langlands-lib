import Langlands.Representation.Archimedean.HarishChandraRadialConjugationTrace
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Topology.PartialHomeomorph.Basic

/-! # Conjugation-invariant profiles in a regular matrix chart -/

noncomputable section

open Function Set
open scoped BigOperators

set_option autoImplicit false

namespace Langlands.Archimedean

variable {G O S V N : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace O] [TopologicalSpace S] [Fintype V] [Fintype N] [DecidableEq N]

private theorem diagonal_entry_mem_of_charpoly_eq (a b : N → ℂ)
    (h : (Matrix.diagonal a).charpoly = (Matrix.diagonal b).charpoly) (i : N) :
    ∃ j, a i = b j := by
  have he := congrArg (Polynomial.eval (a i)) h
  simp only [Matrix.charpoly_diagonal, Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C] at he
  have hz : (∏ j, (a i - a j)) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
  rw [hz] at he
  obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp he.symm
  exact ⟨j, sub_eq_zero.mp hj⟩

omit [TopologicalSpace G] [Fintype V] in
private theorem matrix_charpoly_conj (ρ : G →* (V → Matrix N N ℂ)) (x y : G) (v : V) :
    (ρ (y * x * y⁻¹) v).charpoly = (ρ x v).charpoly := by
  let τ : G →* Matrix N N ℂ := {
    toFun := fun g => ρ g v
    map_one' := congrFun (map_one ρ) v
    map_mul' := fun g h => congrFun (map_mul ρ g h) v }
  change (τ (y * x * y⁻¹)).charpoly = (τ x).charpoly
  rw [map_mul, map_mul]
  let u : Gˣ := ⟨y, y⁻¹, mul_inv_cancel y, inv_mul_cancel y⟩
  have h := Matrix.charpoly_units_conj (Units.map τ u) (τ x)
  rw [← Matrix.coe_units_inv] at h
  exact h

/-- In a product conjugation chart with simple block spectra at the base slice
parameter, nearby slice parameters distinguish conjugacy classes. A function
depending only on those parameters is conjugation invariant among points of
the chart over a sufficiently small product neighborhood. -/
def MatrixConjugationChartProfilesStatement
    {G O S V N : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace O] [TopologicalSpace S]
    [Fintype V] [Fintype N] [DecidableEq N] : Prop :=
  ∀ (ρ : G →* (V → Matrix N N ℂ)), Injective ρ →
    ∀ (e : OpenPartialHomeomorph (O × S) G) (a : O → G) (b : S → G)
      (c : V → N → S → ℂ) (z : S),
      EqOn e (fun p => a p.1 * b p.2 * (a p.1)⁻¹) e.source →
      (∀ t, ρ (b t) = fun v => Matrix.diagonal (fun i => c v i t)) →
      (∀ v i, Continuous (c v i)) → (∀ v, Injective (fun i => c v i z)) →
      ∃ U : Set S, IsOpen U ∧ z ∈ U ∧
        (∀ t ∈ U, ∀ v, Injective (fun i => c v i t)) ∧
        ∀ (A : Set O) (B : Set S), IsOpen A → IsOpen B → B ⊆ U → A ×ˢ B ⊆ e.source →
          ∀ (f : G → ℂ) (q : S → ℂ),
            (∀ p ∈ A ×ˢ B, f (e p) = q p.2) →
            ∀ p ∈ A ×ˢ B, IsConjugationInvariantNear f (e p)

theorem matrixConjugationChartProfiles :
    MatrixConjugationChartProfilesStatement (G := G) (O := O) (S := S) (V := V) (N := N) := by
  intro ρ hρ e a b c z he hdiag hc hsimple
  let W (v : V) (i j : N) : Set S :=
    {t | dist (c v i t) (c v i z) < dist (c v i t) (c v j z)}
  let U := ⋂ v, ⋂ i, ⋂ j : {j : N // j ≠ i}, W v i j
  have hU : IsOpen U :=
    isOpen_iInter_of_finite fun v => isOpen_iInter_of_finite fun i =>
      isOpen_iInter_of_finite fun j =>
        isOpen_lt ((hc v i).dist continuous_const) ((hc v i).dist continuous_const)
  have hz : z ∈ U := by
    refine mem_iInter.mpr fun v => mem_iInter.mpr fun i => mem_iInter.mpr fun j => ?_
    change dist (c v i z) (c v i z) < dist (c v i z) (c v j z)
    rw [dist_self, dist_pos]
    exact fun h => j.property ((hsimple v h).symm)
  have hlabel {t t' : S} (ht : t ∈ U) (ht' : t' ∈ U) (v : V) {i j : N}
      (h : c v i t = c v j t') : i = j := by
    by_contra hij
    have h₁ : t ∈ W v i j :=
      mem_iInter.mp (mem_iInter.mp (mem_iInter.mp ht v) i) ⟨j, fun h => hij h.symm⟩
    have h₂ : t' ∈ W v j i :=
      mem_iInter.mp (mem_iInter.mp (mem_iInter.mp ht' v) j) ⟨i, hij⟩
    change dist (c v i t) (c v i z) < dist (c v i t) (c v j z) at h₁
    change dist (c v j t') (c v j z) < dist (c v j t') (c v i z) at h₂
    rw [h] at h₁
    exact (not_lt_of_ge h₁.le) h₂
  refine ⟨U, hU, hz, fun _ ht v _ _ h => hlabel ht ht v h, ?_⟩
  intro A B hA hB hBU hsource f q hf p hp
  let Q := A ×ˢ B
  have hQ : IsOpen (e '' Q) := by
    have heQ : e '' Q = e.target ∩ e.symm ⁻¹' Q := by
      rw [← e.image_source_inter_eq', inter_eq_right.mpr hsource]
    rw [heQ]
    exact e.continuousOn_invFun.isOpen_inter_preimage e.open_target (hA.prod hB)
  have hspectrum (p : O × S) (hp : p ∈ Q) (v : V) :
      (ρ (e p) v).charpoly = (Matrix.diagonal (fun i => c v i p.2)).charpoly := by
    rw [he (hsource hp), matrix_charpoly_conj, hdiag]
  refine ⟨e '' Q, hQ, mem_image_of_mem e hp, ?_⟩
  intro x y hx hy
  obtain ⟨p, hp, rfl⟩ := hx
  obtain ⟨p', hp', hy⟩ := hy
  have hb : b p.2 = b p'.2 := by
    apply hρ
    rw [hdiag, hdiag]
    funext v
    congr 1
    funext i
    have hm := matrix_charpoly_conj ρ (e p) y v
    rw [← hy, hspectrum p hp, hspectrum p' hp'] at hm
    obtain ⟨j, hj⟩ := diagonal_entry_mem_of_charpoly_eq _ _ hm.symm i
    rwa [← hlabel (hBU hp.2) (hBU hp'.2) v hj] at hj
  have hp₀ : (p.1, p'.2) ∈ e.source := hsource ⟨hp.1, hp'.2⟩
  have hsame : e p = e (p.1, p'.2) := by
    rw [he (hsource hp), he hp₀]
    exact congrArg (fun x => a p.1 * x * (a p.1)⁻¹) hb
  have hparameter := congrArg Prod.snd (e.injOn (hsource hp) hp₀ hsame)
  rw [← hy, hf p' hp', hf p hp, hparameter]

end Langlands.Archimedean
