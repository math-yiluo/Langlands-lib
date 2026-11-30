import Langlands.Global.AdelicTruncationSectorGeometry

/-! # Comparable increments extend from a dense subset by continuity

The comparable-increment bound of Delorme's Lemma 7.2 compares a discrepancy `Δ t x` at a
cutoff `t` and at `t + s`, uniformly for `x` in bounded subsets of a parameter set. If the
discrepancies are continuous in `x` on a set `U` at every regular cutoff, and the bound holds on
bounded subsets of a subset `U'` of `U` that is dense in `U`, then it holds on bounded subsets of
`U` with the same kind of constants: a bounded subset of `U` is approximated by the points of
`U'` within distance one of it, which again form a bounded set.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Set Metric
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global.StandardParabolicFamily

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G)

/-- **Comparable increments extend from a dense subset.** Let `U' ⊆ U ⊆ closure U'` be sets of
parameters and `Δ t x` complex numbers depending on a cutoff `t` in the coordinates `eT` and a
parameter `x`. Assume that `Δ t` is continuous on `U` whenever `eT⁻¹ t` is regular above `R₀`,
and that for every margin `δ > 0` and every bounded `B₀ ⊆ U'` there are `B ≥ 0`, `ε > 0` with
`dist (Δ t x) (Δ (t + s) x) ≤ B e^{-ε ‖t‖}` for `x ∈ B₀`, `t, s` in the sector of margin `δ`,
`eT⁻¹ t` regular above `R₀` and `‖s‖ ≤ ‖t‖`. Then the same holds for every bounded `B₀ ⊆ U`. -/
def DenseComparableIncrementsStatement : Prop :=
  ∀ {n nT : ℕ} (eT : V fam.T ≃ₗ[ℝ] (Fin nT → ℝ)) (R₀ : ℝ) (U U' : Set (Fin n → ℝ))
    (Δ : (Fin nT → ℝ) → (Fin n → ℝ) → ℂ),
    U' ⊆ U → U ⊆ closure U' →
    (∀ t, fam.IsRegularTruncationParameter R₀ (eT.symm t) → ContinuousOn (Δ t) U) →
    (∀ δ : ℝ, 0 < δ → ∀ B₀ ⊆ U', Bornology.IsBounded B₀ →
      ∃ B ε : ℝ, 0 ≤ B ∧ 0 < ε ∧ ∀ x ∈ B₀,
        ∀ t ∈ fam.truncationSector eT δ, ∀ s ∈ fam.truncationSector eT δ,
          fam.IsRegularTruncationParameter R₀ (eT.symm t) → ‖s‖ ≤ ‖t‖ →
          dist (Δ t x) (Δ (t + s) x) ≤ B * Real.exp (-ε * ‖t‖)) →
    ∀ δ : ℝ, 0 < δ → ∀ B₀ ⊆ U, Bornology.IsBounded B₀ →
      ∃ B ε : ℝ, 0 ≤ B ∧ 0 < ε ∧ ∀ x ∈ B₀,
        ∀ t ∈ fam.truncationSector eT δ, ∀ s ∈ fam.truncationSector eT δ,
          fam.IsRegularTruncationParameter R₀ (eT.symm t) → ‖s‖ ≤ ‖t‖ →
          dist (Δ t x) (Δ (t + s) x) ≤ B * Real.exp (-ε * ‖t‖)

omit [NumberField F] in
/-- A cutoff regular above `R₀` plus a point of a sector of positive margin is regular above
`R₀`. -/
theorem isRegularTruncationParameter_add_of_mem_truncationSector {nT : ℕ}
    (eT : V fam.T ≃ₗ[ℝ] (Fin nT → ℝ)) {R₀ δ : ℝ} (hδ : 0 < δ) {t s : Fin nT → ℝ}
    (ht : fam.IsRegularTruncationParameter R₀ (eT.symm t)) (hs : s ∈ fam.truncationSector eT δ) :
    fam.IsRegularTruncationParameter R₀ (eT.symm (t + s)) := by
  rw [map_add]
  refine ⟨add_mem ht.1 hs.1, fun α hα => ?_⟩
  have hS : 0 ≤ eval fam.T α (eT.symm s) :=
    (mul_nonneg hδ.le (norm_nonneg s)).trans (hs.2 α hα)
  rw [map_add]
  linarith [ht.2 α hα]

omit [NumberField F] in
/-- Apply the bound on `U'` to the points of `U'` within distance one of `B₀`, and pass to the
limit at a point of `B₀` by continuity within `U`. -/
theorem denseComparableIncrements : fam.DenseComparableIncrementsStatement := by
  intro n nT eT R₀ U U' Δ hU'U hUcl hcont hinc δ hδ B₀ hB₀ hbd
  let B₁ : Set (Fin n → ℝ) := U' ∩ thickening 1 B₀
  obtain ⟨B, ε, hB, hε, hbound⟩ := hinc δ hδ B₁ inter_subset_left
    (hbd.thickening.subset inter_subset_right)
  refine ⟨B, ε, hB, hε, fun x hx t ht s hs hreg hst => ?_⟩
  have hxU : x ∈ U := hB₀ hx
  let W : Set (Fin n → ℝ) := U' ∩ ball x 1
  have hW : W ⊆ B₁ := fun y hy =>
    ⟨hy.1, mem_thickening_iff.mpr ⟨x, hx, mem_ball.mp hy.2⟩⟩
  have hxW : x ∈ closure W := by
    have h := isOpen_ball.inter_closure ⟨mem_ball_self one_pos, hUcl hxU⟩
    rwa [inter_comm] at h
  have hWU : W ⊆ U := inter_subset_left.trans hU'U
  have hregts := fam.isRegularTruncationParameter_add_of_mem_truncationSector eT hδ hreg hs
  have h₁ : ContinuousWithinAt (Δ t) W x := ((hcont t hreg) x hxU).mono hWU
  have h₂ : ContinuousWithinAt (Δ (t + s)) W x := ((hcont (t + s) hregts) x hxU).mono hWU
  exact ContinuousWithinAt.closure_le hxW (h₁.dist h₂) continuousWithinAt_const
    fun y hy => hbound y (hW hy) t ht s hs hreg hst

end Langlands.Global.StandardParabolicFamily
