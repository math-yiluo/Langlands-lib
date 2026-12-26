import Langlands.Representation.Parahoric.Ordered
import Langlands.Representation.Parahoric.Adjunction
import Mathlib.CategoryTheory.Adjunction.Unique

/-! # Changing a compatible parahoric decomposition -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Langlands.Parahoric.Pair

open CategoryTheory SmoothRep
universe u

variable {G L : Type u} [Group G] [Group L] [TopologicalSpace G] [TopologicalSpace L]
  {ι : L →* G} (D E : Pair ι)

/-- Factorization of a subgroup by its two intersections. -/
def Factors (A B C : Subgroup G) : Prop :=
  ∀ g ∈ A, ∃ b ∈ A ⊓ B, ∃ c ∈ A ⊓ C, b * c = g

/-- The four intersection conditions for two decompositions with the same Levi. -/
def Compatible : Prop :=
  Factors D.U E.U E.V ∧ Factors D.V E.U E.V ∧
  Factors E.U D.U D.V ∧ Factors E.V D.U D.V

variable {D E} in
theorem Compatible.symm (h : D.Compatible E) : E.Compatible D :=
  ⟨h.2.2.1, h.2.2.2, h.1, h.2.1⟩

omit [TopologicalSpace G] in
private theorem Factors.forward {A B C : Subgroup G} (h : Factors A B C) :
    ∀ g ∈ A, ∃ b ∈ B, ∃ c ∈ C, b * c = g := by
  intro g hg
  obtain ⟨b,hb,c,hc,he⟩ := h g hg
  exact ⟨b,hb.2,c,hc.2,he⟩

omit [TopologicalSpace G] in
private theorem Factors.reverse {A B C : Subgroup G} (h : Factors A B C) :
    ∀ g ∈ A, ∃ c ∈ C, ∃ b ∈ B, c * b = g := by
  intro g hg
  obtain ⟨b,hb,c,hc,he⟩ := h.forward g⁻¹ (A.inv_mem hg)
  exact ⟨c⁻¹,C.inv_mem hc,b⁻¹,B.inv_mem hb,by rw [← mul_inv_rev, he, inv_inv]⟩

variable [IsTopologicalGroup G] [CompactSpace G]

/-- Inserting the new opposite factor, then removing the old first factor. -/
theorem change_avg (h : D.Compatible E) (N : S G) (x : N) :
    avg N E.U (avg N D.U (avg N D.V x)) = avg N E.U (avg N E.V (avg N D.V x)) := by
  rw [← avg_insert N D.U D.V E.V h.2.2.2.forward, avg_insert N E.U E.V D.U h.1.forward]

/-- The comparison of restriction images averages by the new first factor. -/
def changeMap (h : D.Compatible E) : D.res ⟶ E.res where
  app N := ofHom
    { toLinearMap := ((avg N E.U).comp (hom (D.op N)).range.toSubmodule.subtype).codRestrict
        (hom (E.op N)).range.toSubmodule (by
          rintro ⟨_, x, rfl⟩
          exact ⟨avg N D.V x, (D.change_avg E h N x).symm⟩)
      isIntertwining' l := LinearMap.ext fun x => Subtype.ext
        (avg_normalizer N E.U (E.normU l) x.val) }
  naturality {X Y} f := hom_ext fun x => Subtype.ext (avg_natural E.U (hom f) x.val).symm

theorem changeMap_apply (h : D.Compatible E) (N : S G) (x : D.res.obj N) :
    (hom ((D.changeMap E h).app N) x).val = avg N E.U x.val := rfl

theorem changeMap_project (h : D.Compatible E) (N : S G) (x : N) :
    hom ((D.changeMap E h).app N) (hom (D.project N) x) =
      hom (E.project N) (avg N D.V x) := Subtype.ext (D.change_avg E h N x)

variable [T2Space G] [TotallyDisconnectedSpace G]

theorem changeMap_injective (h : D.Compatible E) (N : S G) :
    Function.Injective (hom ((D.changeMap E h).app N)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have he : avg N E.U x.val = 0 := congrArg Subtype.val hx
  have hf := avg_insert N D.V D.U E.U h.2.2.1.reverse x.val
  rw [avg_id N D.U (fun _ hg => D.res_fixed N x hg), he, map_zero] at hf
  exact Subtype.ext (avg_injective_on_product N D.U D.V x.val x.property hf.symm)

theorem changeMap_bijective (h : D.Compatible E) (N : S G) :
    Function.Bijective (hom ((D.changeMap E h).app N)) := by
  refine ⟨D.changeMap_injective E h N, E.surjective_res_of_finite (D.changeMap E h) ?_ N⟩
  intro X hX
  let := E.res_finite X
  let f := hom ((D.changeMap E h).app X)
  let g := hom ((E.changeMap D h.symm).app X)
  have hs : Function.Surjective (f.toLinearMap.comp g.toLinearMap) :=
    LinearMap.surjective_of_injective ((D.changeMap_injective E h X).comp
      (E.changeMap_injective D h.symm X))
  intro y
  obtain ⟨x,hx⟩ := hs y
  exact ⟨g x,hx⟩

/-- Compatible decompositions give naturally isomorphic restrictions. -/
def changeRes (h : D.Compatible E) : D.res ≅ E.res :=
  NatIso.ofComponents (fun X => SmoothRep.mkIso ((hom ((D.changeMap E h).app X)).ofBijective
    (D.changeMap_bijective E h X))) (fun _ => (D.changeMap E h).naturality _)

variable [IsTopologicalGroup L] [CompactSpace L] [T2Space L] [TotallyDisconnectedSpace L]

/-- Compatible decompositions give naturally isomorphic inductions. -/
def changeInd (h : D.Compatible E) : D.ind ≅ E.ind :=
  (D.rightAdj.ofNatIsoLeft (E.changeRes D h.symm).symm).rightAdjointUniq E.rightAdj

/-- On inducing functions the comparison averages on the left by the new opposite factor. -/
theorem changeInd_apply (h : D.Compatible E) (M : S L) (x : D.ind.obj M) (g : G) :
    ev ι M g (hom ((D.changeInd E h).hom.app M) x).val =
      ev ι M 1 (avg ((functions ι).obj M) E.V (((functions ι).obj M).representation g x.val)) := by
  let a := D.rightAdj.ofNatIsoLeft (E.changeRes D h.symm).symm
  have he : (D.changeInd E h).hom.app M =
      E.rightAdj.homEquiv (D.ind.obj M) M (a.counit.app M) :=
    (E.rightAdj.homEquiv (D.ind.obj M) M).symm_apply_eq.mp
      (Adjunction.homEquiv_symm_rightAdjointUniq_hom_app a E.rightAdj M)
  rw [he, E.rightAdj_apply]
  change hom (D.rightAdj.counit.app M)
    (hom ((E.changeMap D h.symm).app (D.ind.obj M))
      (hom (E.project (D.ind.obj M)) ((D.ind.obj M).representation g x))) = _
  rw [E.changeMap_project, D.rightCounit_apply]
  exact congrArg (ev ι M 1) (avg_natural E.V (hom (SmoothRep.imageι (D.standard.app M)))
    ((D.ind.obj M).representation g x))

end Langlands.Parahoric.Pair
