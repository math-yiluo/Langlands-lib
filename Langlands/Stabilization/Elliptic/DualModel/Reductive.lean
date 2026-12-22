import Langlands.Stabilization.Elliptic.DualModel.Closed
import Langlands.Stabilization.Elliptic.DualModel.Unipotent
import Langlands.GroupScheme.Reductive.CharZeroSemisimplicityProof
import Langlands.GroupScheme.Reductive.ToPseudoReductive
import Langlands.GroupScheme.Reductive.InvariantLinearForm

/-! # Complete reducibility and unipotent normal subgroups of the matrix dual group -/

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

theorem hasStableComplements_rep_range : HasStableComplements (rep D φ).range := by
  intro W hW
  have hpr : IsPseudoReductive (complexDual D) :=
    (splitPinning (dualDatum D) ℂ).isConnectedReductive.isPseudoReductive
  have hss := reductiveCharZeroSemisimplicityStatement ℂ (complexDual D) hpr
    (Fin (bigN D (Q := Q))) (bigRep D φ)
  let σ : Subrepresentation (bigRep D φ).rationalRepresentation :=
    ⟨W, fun g v hv => by
      rw [MatrixRepresentation.rationalRepresentation_apply]
      exact hW _ ⟨g, rfl⟩ v hv⟩
  obtain ⟨τ, hτ⟩ := exists_isCompl σ
  refine ⟨τ.toSubmodule, ?_, ?_⟩
  · have h1 := congrArg Subrepresentation.toSubmodule hτ.inf_eq_bot
    have h2 := congrArg Subrepresentation.toSubmodule hτ.sup_eq_top
    rw [Subrepresentation.toSubmodule_inf] at h1
    rw [Subrepresentation.toSubmodule_sup] at h2
    exact ⟨disjoint_iff.mpr h1, codisjoint_iff.mpr h2⟩
  · rintro _ ⟨g, rfl⟩ w hw
    have := τ.apply_mem_toSubmodule g hw
    rwa [MatrixRepresentation.rationalRepresentation_apply] at this

/-- A normal subgroup of the matrix dual group consisting of unipotent matrices is trivial. -/
theorem rep_range_unipotent_normal (N : Subgroup (rep D φ).range) (hN : N.Normal)
    (hu : ∀ g ∈ N, IsNilpotent ((g : GL (Fin (bigN D (Q := Q))) ℂ).val - 1)) : N = ⊥ := by
  let N' : Subgroup (GL (Fin (bigN D (Q := Q))) ℂ) := N.map (rep D φ).range.subtype
  have h := eq_one_of_unipotent_normalized (rep D φ).range (hasStableComplements_rep_range D φ) N'
    (by rintro _ ⟨g, _, rfl⟩; exact g.2)
    (by
      rintro h hh _ ⟨g, hg, rfl⟩
      refine ⟨⟨h, hh⟩ * g * (⟨h, hh⟩ : (rep D φ).range)⁻¹, hN.conj_mem g hg _, ?_⟩
      simp only [Subgroup.coe_subtype, Subgroup.coe_mul, Subgroup.coe_inv])
    (by
      rintro _ ⟨g, hg, rfl⟩
      exact hu g hg)
  rw [Subgroup.eq_bot_iff_forall]
  intro g hg
  apply Subtype.ext
  exact h _ ⟨g, hg, rfl⟩

end Langlands.Stabilization.Elliptic.DualModelConstruction
