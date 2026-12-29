import Langlands.Stabilization.Ordinary.Local.JordanGermBases
import Langlands.Stabilization.Ordinary.Local.JordanGermDimensionProof
import Langlands.Stabilization.Ordinary.Local.TraceGermSpansProof

/-! # Selecting ordinary and stable Shalika bases under a Jordan count -/

open Filter Topology Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Stabilization.Local.Weighted Langlands.Endoscopy.Weighted.OrbitalGerm

set_option autoImplicit false
universe s

namespace Langlands.Stabilization.Ordinary.Local

private theorem row_basis {I M : Type} [AddCommGroup M] [Module ℂ M]
    {L : Submodule ℂ M} [FiniteDimensional ℂ L] {r : I → M} {V W : Set I}
    (h : Submodule.span ℂ (r '' W) = L) (hw : W ⊆ V) : HasGermRowBasis L r V := by
  classical
  obtain ⟨κ, a, _, hs, hi⟩ := exists_linearIndependent' ℂ (fun i : W => r i.val)
  rw [Set.image_eq_range] at h
  have e := hs.trans h
  subst e
  let b := Module.Basis.span hi
  let := FiniteDimensional.fintypeBasisIndex b
  let σ := Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis b).symm
  refine ⟨b.reindex σ, fun k => ⟨(a (σ.symm k)).val, hw (a (σ.symm k)).property, ?_⟩⟩
  rw [Module.Basis.reindex_apply]
  exact (Module.Basis.coe_span_apply hi _).symm

private theorem geometric_dimension (A : Tests.{0,0}) (F : Filter A.Index)
    [FiniteDimensional ℂ (LocalTests A F)] :
    FiniteDimensional ℂ (geometricAt A F) ∧
      Module.finrank ℂ (geometricAt A F) = Module.finrank ℂ (LocalTests A F) := by
  refine ⟨(Submodule.finite_dualAnnihilator_iff (W := vanishing A F)).mpr inferInstance, ?_⟩
  exact (vanishing A F).dualQuotEquivDualAnnihilator.finrank_eq.symm.trans
    Subspace.dual_finrank_eq

theorem jordanGermBases : JordanGermBasesStatement.{s} := by
  intro F _ _ v H hZ G j hj m hc hm D J n ρ hz π p T S U hS hU C R A s L B
  obtain ⟨hfd, hb⟩ := (jordanGermDimension F v).1 H hZ m hc J n ρ hz T S U hS hU
  obtain ⟨hl, he⟩ := geometric_dimension A (regularNear A p C)
  have hle : B ≤ L := inf_le_left
  have : FiniteDimensional ℂ B := Submodule.finiteDimensional_of_le hle
  have hC : IsCompact C := T.finite_toSet.isCompact
  have heq : L = supportedOn A p C :=
    (traceGermImage F v H G j hj m hc hm D J n ρ hz C hC).1
  refine ⟨heq, Submodule.finrank_mono hle, he.le.trans hb,
    ((traceGermLifts F v H G j hj m hc hm D J n ρ hz).2 C hC).1, ?_⟩
  intro g hg V hV
  obtain ⟨ho, ⟨W, hW, hs⟩, _⟩ := traceGermSpans F v H G j hj m hc hm D J n ρ hz C hC g hg
  refine ⟨row_basis ((ho V hV).trans heq.symm) (Set.Subset.refl _), ?_⟩
  have h := hs (V ∩ W) (inter_mem hV hW) Set.inter_subset_right
  rw [← heq] at h
  exact row_basis h fun _ ha => ⟨ha.1.1, ha.2⟩

end Langlands.Stabilization.Ordinary.Local
