import Langlands.Stabilization.Global.BlockLifting

/-! # Lifting a symmetric representative via the tensor transfer graph -/

noncomputable section
set_option autoImplicit false
open scoped Classical CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints

namespace Langlands.Stabilization.Global

universe u i r

theorem blockLifting : BlockLiftingStatement.{u, i, r} := by
  intro ht hfs hp hl hr ha F _ _ G _ W _ _ L a D A e τ B hn hi hf
  obtain ⟨U,hU⟩ := ha ht hfs hp hl hr D τ B.M.K B.M.levels B.M.covers B.M.joint B.M.separate hn
  have hj : ∀ z : (A.H e).X, ofInfinite F (A.group e) (infinite F (A.group e) z.val) ∈
      (A.H e).X := by
    intro z
    have h : HeckeData.mix z.val 1 ∈ (A.H e).X := B.N.joint.centre z 1
    rwa [HeckeData.mix, map_one, ← ofInfinite_eq_pair] at h
  rintro _ ⟨g,rfl⟩
  obtain ⟨T,hT⟩ := hr ht hfs hp hl (A.H e) (A.σ e) B.N.K B.N.levels B.N.covers hj B.N.separate g
  let S := T ∪ (U ∪ B.bound)
  have htS : T ⊆ S := Finset.subset_union_left
  have huS : U ⊆ S := Finset.subset_union_left.trans Finset.subset_union_right
  have hvS : B.bound ⊆ S := Finset.subset_union_right.trans Finset.subset_union_right
  have h := hT S htS
  clear hT
  induction h using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨u,v,hg⟩ := hg
    obtain ⟨w,hw⟩ := hi u
    choose t hmatch using fun p => hf p (v p)
    let f : D.space := ⟨_, (hU S huS w t).1⟩
    refine ⟨f, ?_⟩
    have hm : B.matrix.Matches (B.source.tensor (B.exceptional S hvS) w t)
        (B.target.tensor (B.exceptional S hvS) u v) := by
      apply B.matrix.matches_includeAt (V := ⟨transferBlocks S, B.exceptional S hvS⟩)
      apply B.matrix.matchesAt_tprod
      rintro ⟨_ | p, _⟩ j
      · exact (congrFun hw j).symm
      · exact (congrFun (hmatch p) j).symm
    exact (B.source_eq S hvS f w t rfl).trans
      ((congrArg B.rows ((B.inputs.matches_iff _ _).mp hm).symm).trans
        (B.target_eq S hvS g u v hg).symm)
  | zero =>
    rw [map_zero]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [map_smul]
    exact Submodule.smul_mem _ c hx

end Langlands.Stabilization.Global
