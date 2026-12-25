import Langlands.Stabilization.Global.FamilyLifting

/-! # Global lifting from orbital product formulas -/

noncomputable section
set_option autoImplicit false
open scoped Classical CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints

namespace Langlands.Stabilization.Global

theorem familyLifting : FamilyLiftingStatement := by
  intro ht hfs hp hl hr ha F _ _ G _ W _ _ L a D A e τ M N B hn hu hi hf
  obtain ⟨V,hu,hfact⟩ := hu
  obtain ⟨U,hU⟩ := ha ht hfs hp hl hr D τ M.K M.levels M.covers M.joint M.separate hn
  have hj : ∀ z : (A.H e).X, ofInfinite F (A.group e) (infinite F (A.group e) z.val) ∈
      (A.H e).X := by
    intro z
    have h : HeckeData.mix z.val 1 ∈ (A.H e).X := N.joint.centre z 1
    rwa [HeckeData.mix, map_one, ← ofInfinite_eq_pair] at h
  rintro _ ⟨g,rfl⟩
  obtain ⟨T,hT⟩ := hr ht hfs hp hl (A.H e) (A.σ e) N.K N.levels N.covers hj N.separate g
  let S := T ∪ (U ∪ V)
  have htS : T ⊆ S := Finset.subset_union_left
  have huS : U ⊆ S := Finset.subset_union_left.trans Finset.subset_union_right
  have hvS : V ⊆ S := Finset.subset_union_right.trans Finset.subset_union_right
  have h := hT S htS
  clear hT
  induction h using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨u,v,hg⟩ := hg
    obtain ⟨w,hw⟩ := hi u
    choose t ht using fun p => hf p (v p)
    let f : D.space := ⟨_, (hU S huS w t).1⟩
    refine ⟨f, ?_⟩
    funext j
    obtain ⟨b,hb,hf⟩ := (hfact S hvS).source f w t rfl j
    obtain ⟨c,hc,he⟩ := (hfact S hvS).target g u v hg j
    have hunit : (fun p : {p // p ∉ S} => B.sourceUnit p.val j) =
        (fun p : {p // p ∉ S} => B.stableUnit p.val j) := by
      funext p
      exact congrFun (hu p.val (fun h => p.property (hvS h))) j
    rw [hunit] at hb
    have hfinite : (∏ p ∈ S, (B.place p).transfer (t p) j) =
        ∏ p ∈ S, (B.place p).stable (v p) j :=
      Finset.prod_congr rfl fun p _ => congrFun (ht p) j
    rw [hf, he, hb.unique hc, hfinite, hw]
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
