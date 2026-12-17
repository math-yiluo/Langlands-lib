import Langlands.GroupScheme.TorsorClassifyingStack.Action

/-! # Equivariant comparison with each member of a descent datum -/

noncomputable section
universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

namespace Langlands.GroupScheme.FppfTorsor.Stack

variable {S : Scheme.{u}} {G : GroupScheme S} {X Z : Over S}
    {I : Type (u+1)} {U : I → Over S} {f : ∀ i, U i ⟶ X}
    {D : Datum G f} {V W : Over X.left}

lemma Family.eval_map_left (x : Family D V) (r : Route f V) (t : W ⟶ V)
    (b : (Over.map X.hom).obj W ⟶ U r.i) (w : b.left ≫ (f r.i).left = W.hom)
    (e : t.left ≫ r.a.left = b.left) :
    (eval D ⟨r.i, b, w⟩ (map t x)).left = t.left ≫ (eval D r x).left := by
  rw [eval_map, ← x.compat t (r.pre t)]
  have h := x.natural (𝟙 _) r t
  rw [Category.comp_id] at h
  rw [h]
  exact Route.transfer_eq D (a := (r.pre t).a) (b := b) (Over.OverMorphism.ext e) _

def memberRoute (f : ∀ i, U i ⟶ X) (i : I) (V : Over (U i).left) :
    Route f ((Over.map (f i).left).obj V) where
  i := i
  a := Over.homMk V.hom (by
    change V.hom ≫ (U i).hom = (V.hom ≫ (f i).left) ≫ X.hom
    rw [Category.assoc, Over.w])
  w := rfl

namespace Solution
variable (L : Solution D)

/-- The coordinates of a point in one of the local torsors. -/
def coord (i : I) (V : Over (U i).left) :
    (V ⟶ ((reindex G (f i)).obj L.P).X) ≃ (V ⟶ (obj D i).X) :=
  (L.P.pullbackPointsEquiv (f i).left V).trans
    (L.rep.homEquiv.trans (Family.eval D (memberRoute f i V)))

lemma coord_nat (i : I) {A B : Over (U i).left} (t : B ⟶ A)
    (x : A ⟶ ((reindex G (f i)).obj L.P).X) :
    L.coord i B (t ≫ x) = t ≫ L.coord i A x := by
  let y : A ⟶ (L.P.pullback (f i).left).X := x
  change Family.eval D (memberRoute f i B) (L.rep.homEquiv
    (L.P.pullbackPointsEquiv (f i).left B (t ≫ y))) = _
  rw [L.P.pullbackPointsEquiv_naturality (f i).left t y, L.rep.homEquiv_comp]
  apply Over.OverMorphism.ext
  exact Family.eval_map_left (L.rep.homEquiv (L.P.pullbackPointsEquiv (f i).left A x))
    (memberRoute f i A) ((Over.map (f i).left).map t) (memberRoute f i B).a (memberRoute f i B).w (Over.w t)

lemma coord_smul (i : I) {A : Over (U i).left} (g : A ⟶ ((baseChange (U i).hom).obj G).X)
    (x : A ⟶ ((reindex G (f i)).obj L.P).X) :
    L.coord i A (g • x) = g • L.coord i A x := by
  let e := groupComparison G (f i)
  let k := baseChangePointsEquiv (f i).left ((baseChange X.hom).obj G) A (g ≫ e.inv.hom.hom)
  have hk : Route.grp G (memberRoute f i A) k = g := by
    apply ArrowDescent.group_ext (X := U i)
    refine (Route.grp_left (memberRoute f i A) k).trans ?_
    simp only [k, baseChangePointsEquiv_left, Over.comp_left, Category.assoc, e,
      groupComparison, Descent.pullbackComparison_inv_fst]
  let y : A ⟶ ((L.P.pullback (f i).left).changeGroup e).X := x
  change Family.eval D (memberRoute f i A) (L.rep.homEquiv (L.P.pullbackPointsEquiv (f i).left A
    (g • y))) = g • L.coord i A x
  rw [changeGroup_smul, pullbackPointsEquiv_smul, L.equivariant, Family.eval_act, hk]
  rfl

def localIso (i : I) : ((reindex G (f i)).obj L.P).X ≅ (obj D i).X :=
  Yoneda.ext _ _ (fun x => L.coord i _ x) (fun y => (L.coord i _).symm y)
    (fun x => Equiv.symm_apply_apply _ x) (fun y => Equiv.apply_symm_apply _ y)
    (fun t x => L.coord_nat i t x)

lemma localIso_apply (i : I) {A : Over (U i).left} (x : A ⟶ ((reindex G (f i)).obj L.P).X) :
    x ≫ (L.localIso i).hom = L.coord i A x := by
  change x ≫ L.coord i _ (𝟙 _) = _
  rw [← L.coord_nat, Category.comp_id]

def component (i : I) : (reindex G (f i)).obj L.P ⟶ obj D i where
  iso := L.localIso i
  equivariant g x := by rw [L.localIso_apply, L.localIso_apply, L.coord_smul]

lemma component_eval (r : Route f V) (x : V ⟶ L.P.X)
    (y : Over.mk r.a.left ⟶ ((reindex G (f r.i)).obj L.P).X)
    (h : y.left ≫ projection G (f r.i) L.P = x.left) :
    y ≫ (L.component r.i).iso.hom = Family.eval D r (L.rep.homEquiv x) := by
  let A := Over.mk r.a.left
  let t : (Over.map (f r.i).left).obj A ⟶ V :=
    Over.homMk (𝟙 V.left) ((Category.id_comp V.hom).trans r.w.symm)
  have he : L.P.pullbackPointsEquiv (f r.i).left A y = t ≫ x := by
    apply Over.OverMorphism.ext
    exact h.trans (Category.id_comp _).symm
  change y ≫ (L.localIso r.i).hom = _
  rw [L.localIso_apply]
  change Family.eval D (memberRoute f r.i A)
    (L.rep.homEquiv (L.P.pullbackPointsEquiv (f r.i).left A y)) = _
  rw [he, L.rep.homEquiv_comp]
  apply Over.OverMorphism.ext
  exact (Family.eval_map_left (L.rep.homEquiv x) r t (memberRoute f r.i A).a (memberRoute f r.i A).w
    (Category.id_comp _)).trans (Category.id_comp _)

end Solution
end Langlands.GroupScheme.FppfTorsor.Stack
