import Langlands.Representation.Parahoric.Coefficients.Ordered
import Langlands.Representation.Parahoric.Change

/-! # Change of compatible genuine decompositions over fields of invertible pro-order -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Langlands.Parahoric.Coefficients
open CategoryTheory SmoothRep Compact
universe u v

variable {k : Type v} [Field k] {G L : Type u} [Group G] [Group L]
  [TopologicalSpace G] [TopologicalSpace L] {ι : L →* G}

omit [TopologicalSpace G] in
private theorem forward {A B C : Subgroup G} (h : Pair.Factors A B C) :
    ∀ g ∈ A, ∃ b ∈ B, ∃ c ∈ C, b * c = g := by
  intro g hg
  obtain ⟨b,hb,c,hc,he⟩ := h g hg
  exact ⟨b,hb.2,c,hc.2,he⟩

omit [TopologicalSpace G] in
private theorem backward {A B C : Subgroup G} (h : Pair.Factors A B C) :
    ∀ g ∈ A, ∃ c ∈ C, ∃ b ∈ B, c * b = g := by
  intro g hg
  obtain ⟨b,hb,c,hc,he⟩ := forward h g⁻¹ (A.inv_mem hg)
  exact ⟨c⁻¹,C.inv_mem hc,b⁻¹,B.inv_mem hb,by rw [← mul_inv_rev, he, inv_inv]⟩

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  (D E : Pair ι) (hG : InvertibleProOrder k G)

/-- Inserting the new opposite factor, then removing the old first factor. -/
theorem change_avg (h : D.Compatible E) (N : S k G) (x : N) :
    avg hG N E.U (avg hG N D.U (avg hG N D.V x)) =
      avg hG N E.U (avg hG N E.V (avg hG N D.V x)) := by
  rw [← avg_insert hG N D.U D.V E.V (forward h.2.2.2),
    avg_insert hG N E.U E.V D.U (forward h.1)]

/-- The restriction comparison averages by the new first factor. -/
def changeMap (h : D.Compatible E) : res D hG ⟶ res E hG where
  app N := ofHom
    { toLinearMap := ((avg hG N E.U).comp (hom (op D hG N)).range.toSubmodule.subtype).codRestrict
        (hom (op E hG N)).range.toSubmodule (by
          rintro ⟨_, x, rfl⟩
          exact ⟨avg hG N D.V x, (change_avg D E hG h N x).symm⟩)
      isIntertwining' l := LinearMap.ext fun x => Subtype.ext
        (avg_normalizer hG N E.U (E.normU l) x.val) }
  naturality {X Y} f := hom_ext fun x => Subtype.ext (avg_natural hG E.U (hom f) x.val).symm

theorem changeMap_apply (h : D.Compatible E) (N : S k G) (x : (res D hG).obj N) :
    (hom ((changeMap D E hG h).app N) x).val = avg hG N E.U x.val := rfl

theorem changeMap_project (h : D.Compatible E) (N : S k G) (x : N) :
    hom ((changeMap D E hG h).app N) (hom (project D hG N) x) =
      hom (project E hG N) (avg hG N D.V x) := Subtype.ext (change_avg D E hG h N x)

theorem changeMap_injective (hD : D.IsProduct) (h : D.Compatible E) (N : S k G) :
    Function.Injective (hom ((changeMap D E hG h).app N)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have he : avg hG N E.U x.val = 0 := congrArg Subtype.val hx
  have hf := avg_insert hG N D.V D.U E.U (backward h.2.2.1) x.val
  rw [avg_id hG N D.U (fun _ hg => res_fixed D hG N x hg), he, map_zero] at hf
  exact Subtype.ext (avg_injective_on_product D hG hD N x.val x.property hf.symm)

/-- On vectors in the new image, projecting to the old image and changing back
is the ordered product of the new pair. -/
theorem changeMap_project_image (h : D.Compatible E) (N : S k G) (z : (res E hG).obj N) :
    hom ((changeMap D E hG h).app N) (hom (project D hG N) z.val) =
      hom ((resOp E hG).app N) z := by
  rw [changeMap_project, resOp_apply]
  apply Subtype.ext
  rw [project_val, project_val]
  have hf := avg_insert hG N E.V E.U D.V (backward h.2.1) z.val
  rw [avg_id hG N E.U (fun _ hg => res_fixed E hG N z hg)] at hf
  rw [hf]

theorem changeMap_bijective (hD : D.IsProduct) (hE : E.IsProduct)
    (h : D.Compatible E) (N : S k G) : Function.Bijective (hom ((changeMap D E hG h).app N)) := by
  refine ⟨changeMap_injective D E hG hD h N, fun y => ?_⟩
  obtain ⟨z, hz⟩ := (resOp_bijective E hG hE N).2 y
  exact ⟨hom (project D hG N) z.val, (changeMap_project_image D E hG h N z).trans hz⟩

/-- Compatible genuine decompositions give naturally isomorphic restrictions. -/
def changeRes (hD : D.IsProduct) (hE : E.IsProduct) (h : D.Compatible E) : res D hG ≅ res E hG :=
  NatIso.ofComponents (fun X => SmoothRep.mkIso ((hom ((changeMap D E hG h).app X)).ofBijective
    (changeMap_bijective D E hG hD hE h X))) (fun _ => (changeMap D E hG h).naturality _)

variable (hD : D.IsProduct) (hE : E.IsProduct) (h : D.Compatible E)

theorem changeRes_apply (N : S k G) (x : (res D hG).obj N) :
    (hom ((changeRes D E hG hD hE h).hom.app N) x).val = avg hG N E.U x.val := rfl

theorem changeRes_project (N : S k G) (x : N) :
    hom ((changeRes D E hG hD hE h).hom.app N) (hom (project D hG N) x) =
      hom (project E hG N) (avg hG N D.V x) := changeMap_project D E hG h N x

/-- To invert the comparison, invert the new ordered product on its image
and then project to the old image. -/
theorem changeRes_inv_apply (N : S k G) (y : (res E hG).obj N) :
    hom ((changeRes D E hG hD hE h).inv.app N) y =
      hom (project D hG N) (hom ((resAut E hG hE).inv.app N) y).val := by
  apply changeMap_injective D E hG hD h N
  rw [changeMap_project_image]
  exact (congrArg (fun f => hom f y) ((changeRes D E hG hD hE h).inv_hom_id_app N)).trans
    (congrArg (fun f => hom f y) ((resAut E hG hE).inv_hom_id_app N)).symm

/-- Left averaging by the first subgroup on smooth coinduced functions. -/
def changeSource : functions (k := k) ι ⟶ functions (k := k) ι where
  app M := coeff ((ofHom
    { toLinearMap := avg hG ((functions ι).obj M) D.U
      isIntertwining' l := LinearMap.ext fun x => avg_normalizer hG _ D.U (D.normU l) x } :
      (pull ι D.cont).obj ((functions ι).obj M) ⟶ (pull ι D.cont).obj ((functions ι).obj M)) ≫
    atOne ι D.cont M)
  naturality {M M'} f := hom_ext fun x => ev_ext fun g => by
    let F := functions (k := k) ι
    change ev ι M' 1 (avg hG (F.obj M') D.U
      ((F.obj M').representation g (hom (F.map f) x))) =
        ev ι M' 1 (hom (F.map f) (avg hG (F.obj M) D.U ((F.obj M).representation g x)))
    rw [← (hom (F.map f)).isIntertwining, avg_natural hG D.U (hom (F.map f))]

theorem changeSource_apply (M : S k L) (f : (functions ι).obj M) (g : G) :
    ev ι M g (hom ((changeSource D hG).app M) f) =
      ev ι M 1 (avg hG ((functions ι).obj M) D.U (((functions ι).obj M).representation g f)) := rfl

include h in
/-- The source identity for the standard intertwiner, in product order. -/
theorem change_standard_avg (N : S k G) (x : N) :
    avg hG N D.U (avg hG N D.V (avg hG N E.V x)) =
      avg hG N D.U (avg hG N E.U (avg hG N E.V x)) := by
  rw [← avg_insert hG N D.U D.V E.U (forward h.2.2.1),
    avg_insert hG N E.U E.V D.V (forward h.2.1)]

variable [IsTopologicalGroup L] [CompactSpace L] [T2Space L] [TotallyDisconnectedSpace L]
  (hL : InvertibleProOrder k L)

/-- The right adjoint comparison for the reverse change of restriction. -/
def changeInd (hD : D.IsProduct) (hE : E.IsProduct) (h : D.Compatible E) : ind D hG ≅ ind E hG :=
  ((rightAdj D hG hL).ofNatIsoLeft (changeRes E D hG hE hD h.symm).symm).rightAdjointUniq
    (rightAdj E hG hL)

/-- On inducing functions the comparison averages on the left by the new opposite factor. -/
theorem changeInd_apply (M : S k L) (x : (ind D hG).obj M) (g : G) :
    ev ι M g (hom ((changeInd D E hG hL hD hE h).hom.app M) x).val =
      ev ι M 1 (avg hG ((functions ι).obj M) E.V (((functions ι).obj M).representation g x.val)) := by
  let a := (rightAdj D hG hL).ofNatIsoLeft (changeRes E D hG hE hD h.symm).symm
  have he : (changeInd D E hG hL hD hE h).hom.app M =
      (rightAdj E hG hL).homEquiv ((ind D hG).obj M) M (a.counit.app M) :=
    ((rightAdj E hG hL).homEquiv ((ind D hG).obj M) M).symm_apply_eq.mp
      (Adjunction.homEquiv_symm_rightAdjointUniq_hom_app a (rightAdj E hG hL) M)
  rw [he, rightAdj_apply]
  change hom ((rightAdj D hG hL).counit.app M)
    (hom ((changeMap E D hG h.symm).app ((ind D hG).obj M))
      (hom (project E hG ((ind D hG).obj M)) (((ind D hG).obj M).representation g x))) = _
  rw [changeMap_project, rightCounit_apply]
  exact congrArg (ev ι M 1) (avg_natural hG E.V (hom (SmoothRep.imageι ((standard D hG).app M)))
    (((ind D hG).obj M).representation g x))

/-- The square on the full function spaces compares the two surjections
onto the standard images. -/
theorem changeInd_onto (M : S k L) (f : (functions ι).obj M) :
    hom ((changeInd D E hG hL hD hE h).hom.app M) (hom (onto (standard D hG) M) f) =
      hom (onto (standard E hG) M) (hom ((changeSource D hG).app M) f) := by
  apply Subtype.ext
  apply ev_ext
  intro g
  rw [changeInd_apply]
  let N := (functions ι).obj M
  let t := hom ((standard D hG).app M)
  change ev ι M 1 (avg hG N E.V (N.representation g (t f))) =
    ev ι M g (hom ((standard E hG).app M) (hom ((changeSource D hG).app M) f))
  rw [← t.isIntertwining, ← avg_natural hG E.V t, standard_natural E hG, changeSource_apply,
    map_one, Module.End.one_apply, project_val]
  dsimp only [t]
  rw [standard_apply, map_one, Module.End.one_apply, change_standard_avg D E hG h]

end Langlands.Parahoric.Coefficients
