import Langlands.Stabilization.Ordinary.Local.RationalGermSupport
import Langlands.Endoscopy.Weighted.OrbitalSupportProof

/-! # Cutting the basis expansion down to a rational class -/

noncomputable section
open Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted Langlands.Endoscopy.Weighted.OrbitalGerm
open Langlands.Whittaker.BruhatCompatibleSupport
open Topology

namespace Langlands.Stabilization.Ordinary.Local

universe u v s w

/-- A cutoff separates one local dual from all the other labels. -/
theorem rationalGermSupport : RationalGermSupportStatement.{u,v,s,w} := by
  classical
  intro A Y _ _ _ _ p P c U J _ b part hb hU
  let D := geometricAt A (classFilter p c)
  have hclosed : IsClosed (Set.range part \ {c}) :=
    (Set.finite_range part).sdiff.isClosed
  have hc : c ∉ Set.range part \ {c} := fun h => h.2 rfl
  obtain ⟨V, hV, hcV, hv⟩ := isTopologicalBasis_isClopen.mem_nhds_iff.mp
    (hclosed.isOpen_compl.mem_nhds hc)
  let ev (q : A.Q) : U →ₗ[ℂ] ℂ :=
    { toFun := fun τ => τ.val q
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have expand (τ : U) (hτ : τ.val ∈ D) :
      ∑ j, (if part j = c then b.repr τ j else 0) • b j = τ := by
    apply Subtype.ext
    apply LinearMap.ext
    intro q
    obtain ⟨f, rfl⟩ := P.onto q
    let g := clopenCutoff (hV.preimage P.cont) f
    have eq (δ : U) (hδ : δ.val ∈ D) : ev (P.test f) δ = ev (P.test g) δ := by
      have h := (Submodule.mem_dualAnnihilator _).mp hδ _
        (P.test_mem_vanishing (c := c) (f := f - g) (fun x hx => by
          change f x - g x = 0
          exact sub_eq_zero.mpr (clopenCutoff_apply_of_mem (hV.preimage P.cont) f
            (x := x) (show P.π x ∈ V by rwa [hx])).symm))
      rw [map_sub, map_sub] at h
      exact sub_eq_zero.mp h
    change ev (P.test f) _ = ev (P.test f) τ
    conv_rhs => rw [eq τ hτ, ← b.sum_repr τ]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, map_smul]
    split_ifs with hj
    · exact congrArg (b.repr τ j • ·) (eq (b j) (by simpa only [D, hj] using hb j))
    · have hzero : ev (P.test g) (b j) = 0 := by
        apply (Submodule.mem_dualAnnihilator _).mp (hb j)
        apply P.test_mem_vanishing
        intro x hx
        apply clopenCutoff_apply_of_notMem
        intro h
        exact hv (show part j ∈ V by rwa [← hx]) ⟨⟨j, rfl⟩, hj⟩
      rw [hzero, smul_zero, zero_smul]
  constructor
  · intro τ hτ j hj
    have h := b.repr_sum_self (fun k => if part k = c then b.repr τ k else 0)
    rw [expand τ hτ] at h
    exact (congrFun h j).trans (ite_eq_right hj)
  let v : {j // part j = c} → D := fun j => ⟨(b j.val).val, by
    have h := hb j.val
    rw [j.property] at h
    exact h⟩
  have hi : LinearIndependent ℂ v := by
    apply LinearIndependent.of_comp D.subtype
    exact (b.linearIndependent.map' U.subtype (LinearMap.ker_eq_bot.mpr
      U.subtype_injective)).comp Subtype.val Subtype.val_injective
  have hs (τ : U) (hτ : τ.val ∈ D) :
      ∑ j, b.repr τ j.val • v j = (⟨τ.val, hτ⟩ : D) := by
    apply D.subtype_injective
    rw [map_sum]
    have h := expand τ hτ
    simp only [ite_smul, zero_smul, ← Finset.sum_filter] at h
    rw [Finset.sum_subtype _ (p := fun j => part j = c) (by simp)] at h
    have h' := congrArg U.subtype h
    rw [map_sum] at h'
    exact h'
  have hspan : ⊤ ≤ Submodule.span ℂ (Set.range v) := by
    intro δ _
    rw [show δ = _ from (hs ⟨δ.val, hU δ.property⟩ δ.property).symm]
    exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self j)))
  let a := Module.Basis.mk hi hspan
  refine ⟨a, fun j => ?_, fun τ hτ j => ?_⟩
  · rw [show a j = v j from Module.Basis.mk_apply hi hspan j]
  · have h := a.repr_sum_self (fun k => b.repr τ k.val)
    simp only [a, Module.Basis.mk_apply, hs τ hτ] at h
    exact congrFun h j

end Langlands.Stabilization.Ordinary.Local
