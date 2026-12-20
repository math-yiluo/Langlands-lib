import Langlands.GroupScheme.Loop.DiscScalars

/-! # Framed torsors under a change of coefficient ring -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
universe u

namespace Langlands.GroupScheme.Loop.DiscScalars

open Descent

section Comparison

variable {S T U V W : Scheme.{u}} (G : GroupScheme S) (a : T ⟶ S) (b : U ⟶ S)
    (x : V ⟶ T) (y : V ⟶ U) (h : x ≫ a = y ≫ b)

/-- Compare iterated pullbacks by projecting to the common base. -/
def comparison : (baseChange x).obj ((baseChange a).obj G) ≅
    (baseChange y).obj ((baseChange b).obj G) :=
  pullbackComparison a x _ h G ≪≫ (pullbackComparison b y _ rfl G).symm

@[reassoc] theorem comparison_fst :
    (comparison G a b x y h).hom.hom.hom.left ≫
        pullback.fst ((baseChange b).obj G).X.hom y ≫ pullback.fst G.X.hom b =
      pullback.fst ((baseChange a).obj G).X.hom x ≫ pullback.fst G.X.hom a := by
  change ((pullbackComparison a x _ h G).hom.hom.hom.left ≫
    (pullbackComparison b y _ rfl G).inv.hom.hom.left) ≫ _ = _
  rw [Category.assoc, pullbackComparison_inv_fst, pullbackComparison_hom_fst]

@[reassoc] private theorem map_fst (z : W ⟶ V) {H J : GroupScheme V} (f : H ⟶ J) :
    ((baseChange z).map f).hom.hom.left ≫ pullback.fst J.X.hom z =
      pullback.fst H.X.hom z ≫ f.hom.hom.left := pullback.lift_fst _ _ _

theorem comparison_natural (z : W ⟶ V) (x' : W ⟶ T) (y' : W ⟶ U)
    (hx : z ≫ x = x') (hy : z ≫ y = y') (h' : x' ≫ a = y' ≫ b) :
    (baseChange z).mapIso (comparison G a b x y h) ≪≫
        pullbackComparison y z y' hy ((baseChange b).obj G) =
      pullbackComparison x z x' hx ((baseChange a).obj G) ≪≫ comparison G a b x' y' h' := by
  apply Iso.ext
  apply Grp.hom_ext
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · change (((baseChange z).map (comparison G a b x y h).hom).hom.hom.left ≫
        (pullbackComparison y z y' hy ((baseChange b).obj G)).hom.hom.hom.left) ≫ _ ≫ _ =
        ((pullbackComparison x z x' hx ((baseChange a).obj G)).hom.hom.hom.left ≫
          (comparison G a b x' y' h').hom.hom.hom.left) ≫ _ ≫ _
      rw [Category.assoc, Category.assoc,
        pullbackComparison_hom_fst_assoc, map_fst_assoc, comparison_fst,
        comparison_fst, pullbackComparison_hom_fst_assoc]
    · rw [Category.assoc, Category.assoc,
        show pullback.snd G.X.hom b = ((baseChange b).obj G).X.hom from rfl,
        pullback.condition]
      rw [← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ y') ((Over.w _).trans (Over.w _).symm)
  · exact (Over.w _).trans (Over.w _).symm

end Comparison

variable {k K : Type u} [CommRing k] [CommRing K] [Algebra k K]
local notation "res" => AffineWeil.restrictScalars k K
variable {S : Scheme.{u}} (G : GroupScheme S)
  {r : Spec (CommRingCat.of (PowerSeries k)) ⟶ S}
  {s : Spec (CommRingCat.of (PowerSeries K)) ⟶ S}
  (h : coeff k K ≫ r = s) (A : CommAlgCat.{u} (CommRingCat.of K))

variable (k) in
theorem disc_coeff : (discSpec A).hom ≫ coeff k K = (discSpec ((res).obj A)).hom := by
  change Spec.map (CommRingCat.ofHom (PowerSeries.map (algebraMap K A))) ≫ _ =
    Spec.map (CommRingCat.ofHom (PowerSeries.map (algebraMap k ((res).obj A))))
  rw [coeff, ← Spec.map_comp]
  congr 1

include h in
theorem disc_comp : (discSpec A).hom ≫ s = (discSpec ((res).obj A)).hom ≫ r := by
  rw [← h, ← Category.assoc, disc_coeff]

/-- The group on the test disc is independent of the choice of coefficients. -/
def groupIso : discGroup (k := CommRingCat.of K) ((baseChange s).obj G) A ≅ discGroup (k := CommRingCat.of k) ((baseChange r).obj G) ((res).obj A) :=
  comparison G s r _ _ (disc_comp h A)

/-- Keep the torsor space and the frame, changing the acting group by the comparison. -/
def framed (p : Framed (k := CommRingCat.of K) ((baseChange s).obj G) A) : Framed (k := CommRingCat.of k) ((baseChange r).obj G) ((res).obj A) where
  P := p.P.changeGroup (groupIso G h A)
  frame := p.frame

def framedInv (p : Framed (k := CommRingCat.of k) ((baseChange r).obj G) ((res).obj A)) : Framed (k := CommRingCat.of K) ((baseChange s).obj G) A where
  P := p.P.changeGroup (groupIso G h A).symm
  frame := p.frame

/-- The two kinds of framed classes correspond bijectively on every test. -/
def equiv : Grassmannian (k := CommRingCat.of K) ((baseChange s).obj G) A ≃
    Grassmannian (k := CommRingCat.of k) ((baseChange r).obj G) ((res).obj A) where
  toFun := Quotient.map (framed G h A) (by
    rintro p q ⟨i, hi⟩
    exact ⟨i.changeGroup (groupIso G h A), hi⟩)
  invFun := Quotient.map (framedInv G h A) (by
    rintro p q ⟨i, hi⟩
    exact ⟨i.changeGroup (groupIso G h A).symm, hi⟩)
  left_inv := by
    rintro ⟨p⟩
    exact Quotient.sound (show (framedInv G h A (framed G h A p)).Rel p from
      ⟨p.P.changeGroupCancel (groupIso G h A), Category.comp_id _⟩)
  right_inv := by
    rintro ⟨p⟩
    exact Quotient.sound (show (framed G h A (framedInv G h A p)).Rel p from
      ⟨p.P.changeGroupCancel (groupIso G h A).symm, Category.comp_id _⟩)

private def reindex {T : Scheme.{u}} {H J : GroupScheme T} (P : FppfTorsor H)
    {e d : H ≅ J} (w : e = d) : (P.changeGroup e).Hom (P.changeGroup d) where
  iso := Iso.refl _
  equivariant := by subst d; simp

private def chain {T : Scheme.{u}} {H : GroupScheme T} {P Q R : FppfTorsor H}
    (e : P.Hom Q) (d : Q.Hom R) : P.Hom R :=
  (show P ⟶ Q from e) ≫ (show Q ⟶ R from d)

private theorem square {T U : Scheme.{u}} {H J : GroupScheme T} {H' J' : GroupScheme U}
    (P : FppfTorsor H) (f : U ⟶ T) (e : H ≅ J) (d : H' ≅ J')
    (i : (baseChange f).obj H ≅ H') (j : (baseChange f).obj J ≅ J')
    (w : (baseChange f).mapIso e ≪≫ j = i ≪≫ d) :
    ∃ u : (((P.changeGroup e).pullback f).changeGroup j).Hom
        (((P.pullback f).changeGroup i).changeGroup d),
      u.iso.hom = 𝟙 (P.pullback f).X := by
  let v := (P.changeGroupPullback e f).changeGroup j
  let t := (P.pullback f).changeGroupTrans ((baseChange f).mapIso e) j
  let l := reindex (P.pullback f) w
  let m := ((P.pullback f).changeGroupTrans i d).symm
  refine ⟨chain v (chain t (chain l m)), ?_⟩
  change (𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 (P.pullback f).X) = _
  simp

variable {A} {B : CommAlgCat.{u} (CommRingCat.of K)}

theorem equiv_map (f : A ⟶ B) (p : Grassmannian (k := CommRingCat.of K) ((baseChange s).obj G) A) :
    mapGrassmannian ((baseChange r).obj G) ((res).map f) (equiv G h A p) =
      equiv G h B (mapGrassmannian ((baseChange s).obj G) f p) := by
  obtain ⟨p⟩ := p
  apply Quotient.sound
  change ((framed G h A p).map ((res).map f)).Rel (framed G h B (p.map f))
  obtain ⟨u, hu⟩ := square p.P (discSpecMap f).left (groupIso G h A) (groupIso G h B)
    (pullbackComparison (discSpec A).hom (discSpecMap f).left (discSpec B).hom
      (Over.w (discSpecMap f)) ((baseChange s).obj G))
    (pullbackComparison (discSpec ((res).obj A)).hom (discSpecMap ((res).map f)).left
      (discSpec ((res).obj B)).hom (Over.w (discSpecMap ((res).map f))) ((baseChange r).obj G))
    (comparison_natural G s r _ _ (disc_comp h A) (discSpecMap f).left _ _
      (Over.w (discSpecMap f)) (Over.w (discSpecMap ((res).map f))) (disc_comp h B))
  refine ⟨u, ?_⟩
  rw [hu]
  exact Category.comp_id (p.map f).frame

/-- Coefficient change for the affine Grassmannian on all affine tests. -/
def grassmannianIso : grassmannian (k := CommRingCat.of K) ((baseChange s).obj G) ≅
    res ⋙ grassmannian (k := CommRingCat.of k) ((baseChange r).obj G) :=
  NatIso.ofComponents (fun A => (equiv G h A).toIso) (by
    intro A B f
    ext p
    exact (equiv_map G h f p).symm)

end Langlands.GroupScheme.Loop.DiscScalars
