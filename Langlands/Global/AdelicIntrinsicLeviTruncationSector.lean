import Langlands.Global.AdelicIntrinsicStandardFamily
import Langlands.Global.AdelicTruncationSectorGeometry

/-! # Dominant truncation sectors in the intrinsic Levi -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme GroupScheme.RealTorusSpace ArthurRelative

variable {F : Type} [Field F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (Q : StandardIndex F G fam.i fam.ν)

local notation "T" => fam.T
local notation "lower" => fam.intrinsicStandardFamily Q
local notation "Δ" => simpleRelativeRoots fam.i fam.ν
local notation "Δₗ" => simpleRelativeRoots (lower).i (lower).ν
local notation "project" => levelProjection fam.connectedReductive fam.maximalSplit fam.ν fam.coroots Q.val

local instance : IsAffineHom (fam.M Q).X.hom := (fam.isCompatible Q).levi.isConnectedReductive.isAffineHom

/-- The cutoff on the lower coroot space, along the relative split directions. -/
def intrinsicLeviTruncationParameter : V T →ₗ[ℝ] V T := LinearMap.id - project

local notation "cutoff" => fam.intrinsicLeviTruncationParameter Q

private theorem intrinsicLeviTruncationParameter_mem (x : V T) :
    cutoff x ∈ (lower).coroots.realCorootSpan := by
  have hRoots : Δₗ = Q.val := (fam.intrinsicStandardRootData Q).2.2.1
  have hSpan := ArthurTruncation.intrinsicCorootSpan_eq fam.connectedReductive fam.maximalSplit
    (lower).connectedReductive (lower).maximalSplit (fam.l Q ≫ fam.p Q) (fam.torus_comp Q)
    (lower).generic fam.coroots (lower).coroots Q hRoots
  rw [hSpan]
  exact sub_levelProjection_mem_span fam.connectedReductive fam.maximalSplit fam.coroots Q.val x

/-- The projection preserves evaluation by each of the Levi simple roots. -/
theorem intrinsicLeviTruncationParameter_eval (x : V T) {α : characterLattice T} (hα : α ∈ Q.val) :
    eval T α (cutoff x) = eval T α x := by
  have hz := (mem_rootAnnihilator _ _).mp
    (levelProjection_mem_rootAnnihilator fam.connectedReductive fam.maximalSplit fam.coroots
      fam.generic Q.property x) α hα
  change eval T α (x - project x) = _
  rw [map_sub, hz, sub_zero]

/-- An ambient regular cutoff projects to a regular cutoff at the same threshold in the
intrinsic Levi, with the same evaluations on its simple roots. -/
theorem isRegularTruncationParameter_intrinsicLevi {R : ℝ} {x : V T}
    (hx : fam.IsRegularTruncationParameter R x) :
    (lower).IsRegularTruncationParameter R (cutoff x) := by
  refine ⟨fam.intrinsicLeviTruncationParameter_mem Q x, fun α hα => ?_⟩
  have hRoots : Δₗ = Q.val := (fam.intrinsicStandardRootData Q).2.2.1
  have hαQ : α ∈ Q.val := hRoots ▸ hα
  change R ≤ eval T α (cutoff x)
  rw [fam.intrinsicLeviTruncationParameter_eval Q x hαQ]
  exact hx.2 α (Q.property hαQ)

/-- On a dominant sector the lower cutoff remains in a dominant sector. For a positive-rank
Levi its norm is bounded below by a positive multiple of the ambient norm. -/
def IntrinsicLeviTruncationSectorStatement {n : ℕ} (eT : V T ≃ₗ[ℝ] (Fin n → ℝ)) : Prop :=
  Q.val.Nonempty → ∃ C > (0 : ℝ), ∃ D > (0 : ℝ),
    (∀ x : V T, ‖eT (cutoff x)‖ ≤ C * ‖eT x‖) ∧
    ∀ (δ : ℝ), 0 < δ → ∀ x : Fin n → ℝ, x ∈ fam.truncationSector eT δ →
      eT (cutoff (eT.symm x)) ∈ (lower).truncationSector eT (δ / C) ∧
        δ / D * ‖x‖ ≤ ‖eT (cutoff (eT.symm x))‖

set_option maxHeartbeats 1500000 in
theorem intrinsicLeviTruncationSector {n : ℕ} (eT : V T ≃ₗ[ℝ] (Fin n → ℝ)) :
    fam.IntrinsicLeviTruncationSectorStatement Q eT := by
  rintro ⟨α, hα⟩
  let c := ((eT.toLinearMap.comp (cutoff)).comp eT.symm.toLinearMap).toContinuousLinearMap
  let a := ((eval T α).comp eT.symm.toLinearMap).toContinuousLinearMap
  let C := 1 + ‖c‖
  let D := 1 + ‖a‖
  have hC : 0 < C := by dsimp only [C]; positivity
  have hD : 0 < D := by dsimp only [D]; positivity
  have hupper (x : V T) : ‖eT (cutoff x)‖ ≤ C * ‖eT x‖ := by
    have h := c.le_opNorm (eT x)
    change ‖eT (cutoff (eT.symm (eT x)))‖ ≤ _ at h
    rw [eT.symm_apply_apply] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _))
  refine ⟨C, hC, D, hD, hupper, fun δ hδ x hx => ?_⟩
  let y := cutoff (eT.symm x)
  have hy : eT.symm (eT y) = y := eT.symm_apply_apply y
  have hyUpper : ‖eT y‖ ≤ C * ‖x‖ := by
    simpa only [eT.apply_symm_apply, y] using hupper (eT.symm x)
  have hRoots : Δₗ = Q.val := (fam.intrinsicStandardRootData Q).2.2.1
  refine ⟨⟨hy.symm ▸ fam.intrinsicLeviTruncationParameter_mem Q (eT.symm x), fun β hβ => ?_⟩, ?_⟩
  · have hβQ : β ∈ Q.val := hRoots ▸ hβ
    change δ / C * ‖eT y‖ ≤ eval T β (eT.symm (eT y))
    rw [hy, fam.intrinsicLeviTruncationParameter_eval Q _ hβQ]
    calc
      _ ≤ δ / C * (C * ‖x‖) := mul_le_mul_of_nonneg_left hyUpper (div_nonneg hδ.le hC.le)
      _ = δ * ‖x‖ := by rw [← mul_assoc, div_mul_cancel₀ _ hC.ne']
      _ ≤ _ := hx.2 β (Q.property hβQ)
  · have h := a.le_opNorm (eT y)
    change ‖eval T α (eT.symm (eT y))‖ ≤ ‖a‖ * ‖eT y‖ at h
    rw [hy, fam.intrinsicLeviTruncationParameter_eval Q _ hα, Real.norm_eq_abs] at h
    have hαBound := (le_abs_self _).trans h
    have hlower : δ * ‖x‖ ≤ D * ‖eT y‖ :=
      ((hx.2 α (Q.property hα)).trans hαBound).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _))
    calc
      _ = (δ * ‖x‖) / D := by ring
      _ ≤ _ := (div_le_iff₀ hD).mpr (mul_comm D ‖eT y‖ ▸ hlower)

end Langlands.Global.StandardParabolicFamily
