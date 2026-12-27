import Langlands.Stabilization.Geometric.Descent.DerivedRestriction
import Langlands.Stabilization.Geometric.Descent.ProperPeriod
import Langlands.Stabilization.Geometric.CoefficientRecursionProof
import Langlands.Stabilization.Geometric.UnipotentSystemSources

/-! # Derived support of stable unipotent coefficients in a resolved system -/

noncomputable section

open Langlands.Global
open scoped Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.Descent

open GeometricRange

variable {F : Type} [Field F] [NumberField F] {G : GlobalKGroup F} {S : Finset (Place F)}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {T : GeometricTests ζ S}
    {D : DistributionBasis ζ S T} {M : CoefficientSystem.{0,0,0,0} F}

/-- Local choices for the derived subspace. In the unipotent part the
extended expansion of a derived vector may have arbitrary nonstable terms,
but its stable components must belong to the derived image. -/
structure DerivedBasis (D : DistributionBasis ζ S T) where
  i : G.Index
  source : DerivedSource G i S
  action : source.Action
  restriction : source.Restriction T
  unipotent : restriction.image action ≤ D.Dunip
  orbital : ∀ a ∈ D.Γorb, a ∈ D.Γunip → D.invariant a ∈ restriction.image action
  adapted : ∀ p, ζ.IsUnipotentPart S p → ∀ d : D.U p, d.val ∈ restriction.image action →
    d ∈ Submodule.span ℂ (D.B p '' {j | (⟨p, j⟩ : D.ΔE) ∉ D.Δ ∨
      (D.B p j).val ∈ restriction.image action})

namespace DerivedBasis

variable (B : DerivedBasis D)

abbrev image := B.restriction.image B.action

def labels : Set ↥D.Δunip := {a | D.endoscopic a.val ∈ B.image}

theorem invariant {C : CoefficientFamilies.{0,0,0,0} D} (hi : C.EllipticInputs)
    (a : D.Γ) (hu : a ∈ D.Γunip) (h : C.aEll a ≠ 0) : D.invariant a ∈ B.image := by
  obtain ⟨c, _, hc⟩ := (hi.1 a h).1
  exact B.orbital a ⟨c, hc⟩ hu

/-- The inverse transfer coefficient out of a derived vector cannot
contribute to a nonderived stable coordinate of the identity part. -/
theorem inverse_zero (a : ↥D.Δunip) (ha : a ∉ B.labels) (j : D.gamma a.val.1)
    (hj : (D.A a.val.1 j).val ∈ B.image) : D.inverse ⟨a.val.1, j⟩ a.val = 0 := by
  obtain ⟨⟨p, k⟩, hu⟩ := a
  have h := B.adapted p ((D.mem_ΔEunipSupport_iff_part _).mp hu.1) (D.A p j) hj
  rw [Module.Basis.mem_span_image] at h
  have he : D.inverse ⟨p, j⟩ ⟨p, k⟩ = (D.B p).repr (D.A p j) k :=
    Finsupp.embDomain_apply_self _ _ _
  rw [he]
  by_contra hn
  exact ha ((h (Finsupp.mem_support_iff.mpr hn)).resolve_left (not_not.mpr hu.2))

/-- One step of the inversion. Only the lower stable labels whose image
is the specified coordinate enter the hypothesis. -/
theorem stable_zero {C : CoefficientFamilies.{0,0,0,0} D} (hi : C.EllipticInputs)
    (hq : G.toMultipleGroup.IsQuasiSplit) (a : ↥D.Δunip) (ha : a ∉ B.labels)
    (hl : ∀ e d, (C.proper.aux e).image d = some a.val → C.lower elliptic ⟨e, d⟩ = 0) :
    C.bEll hq a.val = 0 := by
  rw [CoefficientFamilies.bEll, (coefficientRecursion C).2.2.2.1, sub_eq_zero]
  refine Eq.trans (Finset.sum_eq_zero ?_) (Finset.sum_eq_zero ?_).symm
  · intro j hj
    have hu : (⟨a.val.1, j⟩ : D.Γ) ∈ D.Γunip := (D.mem_Γunip_iff_part _).mpr
      ((D.mem_ΔEunipSupport_iff_part _).mp a.property.1)
    exact mul_eq_zero_of_right _ (B.inverse_zero a ha j
      (B.invariant hi _ hu (Finsupp.mem_support_iff.mp hj)))
  · intro x _
    by_cases h : x.val.2 = a.val.2
    · have hm : (C.proper.aux x.val.1.1).image x.val.1.2 = some a.val := by
        rw [x.property, h]
      rw [hl _ _ hm, mul_zero, zero_mul]
    · exact mul_eq_zero_of_right _ (Finsupp.single_eq_of_ne (Ne.symm h))

end DerivedBasis

/-- Local transfer compatibility on the proper auxiliaries. A stable
unipotent target has unipotent preimages, and transfer into this target
preserves membership in the derived subspaces. -/
structure DerivedSystem (M : CoefficientSystem.{0,0,0,0} F) where
  basis : ∀ i : ↥M.settings, i.val.G.toMultipleGroup.IsQuasiSplit → DerivedBasis i.val.D
  unipotent : ∀ (i : ↥M.settings), i.val.G.toMultipleGroup.IsQuasiSplit →
    ∀ e d (a : ↥i.val.D.Δunip), ((M.transfers i).aux e).image d = some a.val →
      d.val ∈ (M.next i e).val.D.Δunip
  transfer : ∀ i h e (d : ↥((M.transfers i).aux e).basis.Δ) (a : ↥i.val.D.Δunip)
    (he : ((M.transfers i).aux e).image d = some a.val),
    (⟨d.val, unipotent i h e d a he⟩ : ↥(M.next i e).val.D.Δunip) ∈
      (basis (M.next i e) ((M.transfers i).aux e).quasiSplit).labels → a ∈ (basis i h).labels

namespace DerivedSystem

variable (P : DerivedSystem M) (W : M.Resolved)

/-- Support in the derived subset by induction in the simultaneous system.
No assertion of Global Theorem 1 is needed. -/
theorem support (i : ↥M.settings) (h : i.val.G.toMultipleGroup.IsQuasiSplit)
    (a : ↥i.val.D.Δunip) (hn : a ∉ (P.basis i h).labels) :
    (M.families i (W.b i)).bEll h a.val = 0 := by
  induction i using (measure (fun j : ↥M.settings => inductionRank j.val.G)).wf.induction with
  | h i ih =>
    apply (P.basis i h).stable_zero (W.supported i).1 h a hn
    intro e d he
    have hu := P.unipotent i h e d a he
    have hm := mt (P.transfer i h e d a he) hn
    have hb := ih (M.next i e) (PeriodTransfers.rank_decreases i e)
      ((M.transfers i).aux e).quasiSplit ⟨d.val, hu⟩ hm
    have hl := (W.solves i e d).2.2
    refine hl.trans ?_
    split
    · exact hb
    · rfl

end DerivedSystem
end Langlands.Stabilization.Geometric.Descent
