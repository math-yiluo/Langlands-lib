import Langlands.Representation.Parahoric.Coefficients.Stages
import Langlands.Representation.Parahoric.Coefficients.Adjunction

/-! # Induction in stages and its formula on smooth functions -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Langlands.Parahoric.Coefficients

open CategoryTheory SmoothRep Compact
universe u v

variable {k : Type v} [Field k] {G L H : Type u} [Group G] [Group L] [Group H]
  [TopologicalSpace G] [TopologicalSpace L] [TopologicalSpace H]
  {ι : L →* G} {κ : H →* L} (D : Pair ι) (E : Pair κ)
  [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [IsTopologicalGroup L] [CompactSpace L] [T2Space L] [TotallyDisconnectedSpace L]
  (hG : InvertibleProOrder k G) (hL : InvertibleProOrder k L)

/-- Apply the inner standard operator to the functions `l ↦ f (ι l * g)` and then
apply the outer standard operator to the resulting function of `g`. -/
def stagesOnto (M : S k H) :
    (functions (ι.comp κ)).obj M ⟶ (ind D hG).obj ((ind E hL).obj M) :=
  let N := (functions (ι.comp κ)).obj M
  let a : (pull κ E.cont).obj ((pull ι D.cont).obj N) ⟶ M := atOne (ι.comp κ) (D.stages E).cont M
  let b := coeff (N := (pull ι D.cont).obj N) (hι := E.cont) a ≫ onto (standard E hL) M
  coeff (N := N) (hι := D.cont) b ≫ onto (standard D hG) _

/-- Evaluating a nested function at the inner identity after the two standard operators
agrees with the single standard operator. -/
theorem stagesOnto_apply (M : S k H) (f : (functions (ι.comp κ)).obj M) (g : G) :
    ev κ M 1 (ev ι ((ind E hL).obj M) g (hom (stagesOnto D E hG hL M) f).val).val =
      ev (ι.comp κ) M g (hom ((standard (D.stages E) hG).app M) f) := by
  let N := (functions (ι.comp κ)).obj M
  let P := (pull ι D.cont).obj N
  let a : (pull κ E.cont).obj P ⟶ M := atOne (ι.comp κ) (D.stages E).cont M
  let b := coeff (N := P) (hι := E.cont) a
  let c := coeff (N := N) (hι := D.cont) (b ≫ onto (standard E hL) M)
  let y := hom (op D hG N) (N.representation g f)
  change ev κ M 1 (ev ι _ g (hom ((standard D hG).app _) (hom c f))).val = _
  rw [standard_natural D hG c]
  change ev κ M 1 (hom ((standard E hL).app _) (hom b (N.representation 1 y))) = _
  rw [map_one, Module.End.one_apply, standard_natural E hL b, map_one, Module.End.one_apply]
  change hom a (P.representation 1 (hom (op E hL P) y)) = _
  rw [map_one, Module.End.one_apply]
  exact congrArg (hom a) (stages_op D E hG hL N (N.representation g f))

variable [IsTopologicalGroup H] [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H]
  (hH : InvertibleProOrder k H)

/-- The comparison of the right adjoints induced by `stagesRes`. -/
def stagesInd : ind E hL ⋙ ind D hG ≅ ind (D.stages E) hG :=
  (((rightAdj D hG hL).comp (rightAdj E hL hH)).ofNatIsoLeft (stagesRes D E hG hL)).rightAdjointUniq
    (rightAdj (D.stages E) hG hH)

/-- The comparison evaluates the inner function at the identity. -/
theorem stagesInd_apply (M : S k H) (x : (ind D hG).obj ((ind E hL).obj M)) (g : G) :
    ev (ι.comp κ) M g (hom ((stagesInd D E hG hL hH).hom.app M) x).val =
      ev κ M 1 (ev ι ((ind E hL).obj M) g x.val).val := by
  let a := ((rightAdj D hG hL).comp (rightAdj E hL hH)).ofNatIsoLeft (stagesRes D E hG hL)
  let N := (ind D hG).obj ((ind E hL).obj M)
  have he : (stagesInd D E hG hL hH).hom.app M =
      (rightAdj (D.stages E) hG hH).homEquiv N M (a.counit.app M) :=
    ((rightAdj (D.stages E) hG hH).homEquiv N M).symm_apply_eq.mp
      (Adjunction.homEquiv_symm_rightAdjointUniq_hom_app a (rightAdj (D.stages E) hG hH) M)
  rw [he]
  refine (rightAdj_apply (D.stages E) hG hH (N := N) (M := M) (a.counit.app M) x g).trans ?_
  change hom (((rightAdj D hG hL).comp (rightAdj E hL hH)).counit.app M)
    (hom ((stagesRes D E hG hL).inv.app N)
      (hom (project (D.stages E) hG N) (N.representation g x))) = _
  rw [stagesRes_inv_project, Adjunction.comp_counit_app]
  change hom ((rightAdj E hL hH).counit.app M)
    (hom ((res E hL).map ((rightAdj D hG hL).counit.app ((ind E hL).obj M)))
      (hom (project E hL ((res D hG).obj N)) (hom (project D hG N) (N.representation g x)))) = _
  have hp := project_natural E hL (N := (res D hG).obj N) (N' := (ind E hL).obj M)
    ((rightAdj D hG hL).counit.app ((ind E hL).obj M)) (hom (project D hG N) (N.representation g x))
  refine (congrArg (hom ((rightAdj E hL hH).counit.app M)) hp.symm).trans ?_
  refine (rightCounit_apply E hL hH M _).trans ?_
  apply congrArg (fun z : (ind E hL).obj M => ev κ M 1 z.val)
  refine (rightCounit_apply D hG hL ((ind E hL).obj M) (N.representation g x)).trans ?_
  exact (ev_action ι ((ind E hL).obj M) g 1 x.val).trans (by rw [one_mul])

/-- The two maps from the original smooth function space agree under transitivity. -/
theorem stagesInd_onto (M : S k H) :
    stagesOnto D E hG hL M ≫ (stagesInd D E hG hL hH).hom.app M =
      onto (standard (D.stages E) hG) M := by
  apply hom_ext
  intro f
  apply Subtype.ext
  apply ev_ext
  intro g
  exact (stagesInd_apply D E hG hL hH M (hom (stagesOnto D E hG hL M) f) g).trans
    (stagesOnto_apply D E hG hL M f g)

/-- The inverse comparison on projected functions. -/
theorem stagesInd_inv_onto (M : S k H) :
    onto (standard (D.stages E) hG) M ≫ (stagesInd D E hG hL hH).inv.app M =
      stagesOnto D E hG hL M := by
  rw [← stagesInd_onto D E hG hL hH, Category.assoc, Iso.hom_inv_id_app]
  exact Category.comp_id (stagesOnto D E hG hL M)

/-- The inverse recovers every value of the inner function by left translation. -/
theorem stagesInd_inv_apply (M : S k H) (y : (ind (D.stages E) hG).obj M) (g : G) (l : L) :
    ev κ M l (ev ι ((ind E hL).obj M) g (hom ((stagesInd D E hG hL hH).inv.app M) y).val).val =
      ev (ι.comp κ) M (ι l * g) y.val := by
  let e := stagesInd D E hG hL hH
  let x := hom (e.inv.app M) y
  let A := (ind E hL).obj M
  have hx : hom (e.hom.app M) x = y := congrArg (fun f => hom f y) (e.inv_hom_id_app M)
  have hl : ev ι A (ι l * g) x.val = A.representation l (ev ι A g x.val) :=
    x.val.val.property l g
  calc
    _ = ev κ M 1 (A.representation l (ev ι A g x.val)).val := by
      change ev κ M l (ev ι A g x.val).val = ev κ M (1 * l) (ev ι A g x.val).val
      rw [one_mul]
    _ = ev κ M 1 (ev ι A (ι l * g) x.val).val := by rw [hl]
    _ = ev (ι.comp κ) M (ι l * g) (hom (e.hom.app M) x).val :=
      (stagesInd_apply D E hG hL hH M x (ι l * g)).symm
    _ = _ := by rw [hx]

include hH in
theorem stagesOnto_surjective (M : S k H) : Function.Surjective (hom (stagesOnto D E hG hL M)) := by
  intro x
  let e := stagesInd D E hG hL hH
  obtain ⟨f,hf⟩ := onto_surjective (standard (D.stages E) hG) M (hom (e.hom.app M) x)
  refine ⟨f, ?_⟩
  rw [← stagesInd_inv_onto D E hG hL hH]
  change hom (e.inv.app M) (hom (onto (standard (D.stages E) hG) M) f) = x
  rw [hf]
  exact congrArg (fun a => hom a x) (e.hom_inv_id_app M)

end Langlands.Parahoric.Coefficients
