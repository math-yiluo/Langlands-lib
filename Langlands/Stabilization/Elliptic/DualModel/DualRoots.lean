import Langlands.Stabilization.Elliptic.DualModel.Tangent

/-! # Roots of the matrix dual group as weights of polynomial one-parameter subgroups -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Matrix
open Langlands.Endoscopy Langlands.Endoscopy.Nonstandard Langlands.Ngo
open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence
open Langlands.GroupScheme.SplitExistence.ChevalleyData

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Elliptic.DualModelConstruction

variable (D : BasedDatum.{0,0,0}) {Q : Type} [Group Q] [Fintype Q] [DecidableEq Q]
  (φ : Q →* basedAutomorphisms D.datum D.base)

theorem rep_apply_one (h : DualPoints D) (a b : Fin (cdata D).n) :
    (rep D φ h : Matrix _ _ ℂ) (idxEquiv D ⟨(1 : Q), a⟩) (idxEquiv D ⟨(1 : Q), b⟩) =
      (mat D h : Matrix _ _ ℂ) a b := by
  rw [rep_apply]
  simp

/-- The nonzero weights of injective additive polynomial one-parameter subgroups of the matrix
dual group, for the dual torus, are exactly the coroots of the datum. -/
theorem isDualRoot_iff (y : D.Y) :
    (y ≠ 0 ∧ ∃ u : ℂ → GL (Fin (bigN D (Q := Q))) ℂ, Function.Injective u ∧
      (∀ r s, u (r + s) = u r * u s) ∧ (∀ r, u r ∈ (rep D φ).range) ∧
      (∀ i k, ∃ p : Polynomial ℂ, ∀ r, (u r).val i k = p.eval r) ∧
      ∀ (z : DualTorus D) r, rep D φ (dualSection D z) * u r * (rep D φ (dualSection D z))⁻¹ =
        u ((z (Multiplicative.ofAdd y) : ℂ) * r)) ↔
      y ∈ Set.range D.datum.coroot := by
  constructor
  · rintro ⟨hy, u, hinj, hadd, hmem, hpoly, hconj⟩
    choose h hh using hmem
    have hmul : ∀ r s, h (r + s) = h r * h s := by
      intro r s
      apply rep_injective D φ
      rw [map_mul, hh, hh, hh, hadd]
    let u₁ : ℂ → GL (Fin (cdata D).n) ℂ := fun r => mat D (h r)
    have hu₁ : PolyCurve u₁ := by
      refine ⟨fun r s => by simp only [u₁, hmul, map_mul], fun a b => ?_⟩
      obtain ⟨p, hp⟩ := hpoly (idxEquiv D ⟨(1 : Q), a⟩) (idxEquiv D ⟨(1 : Q), b⟩)
      refine ⟨p, fun r => ?_⟩
      rw [← hp r, ← hh r]
      exact (rep_apply_one D φ (h r) a b).symm
    have hinj₁ : Function.Injective u₁ := by
      intro r s hrs
      apply hinj
      rw [← hh, ← hh, mat_injective D hrs]
    refine coroot_of_curve D y hy u₁ hu₁ hinj₁ (fun r => ⟨h r, rfl⟩) (fun z r => ?_)
    have hc : dualSection D z * h r * (dualSection D z)⁻¹ =
        h ((z (Multiplicative.ofAdd y) : ℂ) * r) := by
      apply rep_injective D φ
      rw [map_mul, map_mul, map_inv, hh, hh, hconj]
    simp only [u₁]
    rw [← hc, map_mul, map_mul, map_inv, mat_dualSection]
  · rintro ⟨j, rfl⟩
    exact ⟨D.datum.ne_zero' j, exists_rootCurve D φ j⟩

end Langlands.Stabilization.Elliptic.DualModelConstruction
