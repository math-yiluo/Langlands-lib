import Langlands.GroupScheme.Loop.FrameTranslation

/-! # Compatibility of loop translation with pullback of torsors -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.Loop

set_option maxHeartbeats 1500000 in
private theorem section_pullback {S : Scheme.{u}} (H : GroupScheme S)
    {D D' U U' : Over S} (q : D' ⟶ D) (r : U' ⟶ U) (j : U ⟶ D) (j' : U' ⟶ D')
    (h : j'.left ≫ q.left = r.left ≫ j.left) (g : U ⟶ H.X) :
    baseChangePointsEquiv q.left ((baseChange D.hom).obj H) (Over.mk j'.left)
      ((sectionsEquiv H j').symm (r ≫ g) ≫
        (Descent.pullbackComparison D.hom q.left D'.hom (Over.w q) H).inv.hom.hom) =
      (Over.homMk r.left h.symm : (Over.map q.left).obj (Over.mk j'.left) ⟶ Over.mk j.left) ≫
        (sectionsEquiv H j).symm g := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · let a := (sectionsEquiv H j').symm (r ≫ g)
    let b := (Descent.pullbackComparison D.hom q.left D'.hom (Over.w q) H).inv.hom.hom
    let c := pullback.fst ((baseChange D.hom).obj H).X.hom q.left
    let d := pullback.fst H.X.hom D.hom
    change ((a.left ≫ b.left) ≫ c) ≫ d = (r.left ≫ ((sectionsEquiv H j).symm g).left) ≫ d
    have hb : b.left ≫ c ≫ d = pullback.fst H.X.hom D'.hom :=
      Descent.pullbackComparison_inv_fst D.hom q.left D'.hom (Over.w q) H
    erw [Category.assoc, Category.assoc, hb, Category.assoc]
    exact (sectionsEquiv_symm_fst H j' (r ≫ g)).trans
      (congrArg (r.left ≫ ·) (sectionsEquiv_symm_fst H j g)).symm
  · exact (Over.w _).trans (Over.w _).symm

variable {k : CommRingCat.{u}} {G : GroupScheme (Spec (CommRingCat.of (PowerSeries k)))}
    {A B : CommAlgCat.{u} k}

set_option maxHeartbeats 1500000 in
/-- Reframing commutes with changing the coefficients of a framed torsor. -/
theorem Framed.map_reframe (f : A ⟶ B) (g : (loop G).obj A) (x : Framed G A) :
    (x.reframe g).map f = (x.map f).reframe ((loop G).map f g) := by
  let q := discSpecMap f
  let r := puncturedSpecMap f
  let Z := Over.mk (puncture B).left
  let i : (Over.map q.left).obj Z ⟶ Over.mk (puncture A).left :=
    Over.homMk r.left (puncture_naturality f).symm
  let e := Descent.pullbackComparison (discSpec A).hom q.left (discSpec B).hom (Over.w q) G
  have h (y : Framed G A) : y.P.pullbackPointsEquiv q.left Z (y.map f).frame = i ≫ y.frame := by
    apply Over.OverMorphism.ext
    exact map_frame_fst f y
  suffices he : ((x.reframe g).map f).frame =
      (loopEquiv G B).symm ((loop G).map f g) • (x.map f).frame by
    exact congrArg (fun t => Framed.mk (x.map f).P t) he
  erw [(x.P.pullback q.left).changeGroup_smul e]
  apply (x.P.pullbackPointsEquiv q.left Z).injective
  erw [FppfTorsor.pullbackPointsEquiv_smul, h x]
  have hg : baseChangePointsEquiv q.left (discGroup G A) Z
      ((loopEquiv G B).symm ((loop G).map f g) ≫ e.inv.hom.hom) =
      i ≫ (loopEquiv G A).symm g :=
    section_pullback G q r (puncture A) (puncture B) (puncture_naturality f) g
  erw [hg, ← ModObj.comp_smul]
  exact h (x.reframe g)

/-- The induced action on isomorphism classes commutes with coefficient extension. -/
theorem map_translate (f : A ⟶ B) (g : (loop G).obj A) (x : Grassmannian G A) :
    mapGrassmannian G f (translate g x) = translate ((loop G).map f g) (mapGrassmannian G f x) := by
  refine Quotient.inductionOn x fun y => ?_
  exact congrArg (Quotient.mk _) (Framed.map_reframe f g y)

@[simp] theorem translate_one (x : Grassmannian G A) : translate (G := G) (A := A) 1 x = x := by
  refine Quotient.inductionOn x fun y => ?_
  have h : y.reframe 1 = y := by
    unfold Framed.reframe
    rw [map_one, one_smul]
  exact congrArg (Quotient.mk _) h

theorem translate_mul (g h : (loop G).obj A) (x : Grassmannian G A) :
    translate (g * h) x = translate g (translate h x) := by
  refine Quotient.inductionOn x fun y => ?_
  have he : y.reframe (g * h) = (y.reframe h).reframe g := by
    unfold Framed.reframe
    rw [map_mul, mul_smul]
  exact congrArg (Quotient.mk _) he

theorem translate_ofCoset [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (g h : (loop G).obj A) :
    translate g (ofCoset G A (QuotientGroup.mk h)) = ofCoset G A (QuotientGroup.mk (g * h)) := by
  have he : (ofLoop G h).reframe g = ofLoop G (g * h) := by
    unfold ofLoop Framed.reframe
    rw [map_mul]
    rfl
  exact congrArg (Quotient.mk _) he

/-- The natural endomorphism defined by one loop over the base ring. -/
def translateNat (g : (loop G).obj (CommAlgCat.of k k)) : grassmannian G ⟶ grassmannian G where
  app A := TypeCat.ofHom (translate ((loop G).map (CommAlgCat.ofHom (Algebra.ofId k A)) g))
  naturality A B f := by
    ext x
    let i (R : CommAlgCat.{u} k) : CommAlgCat.of k k ⟶ R := CommAlgCat.ofHom (Algebra.ofId k R)
    have hi : i A ≫ f = i B := by
      apply CommAlgCat.hom_ext
      exact AlgHom.ext (fun t => f.hom.commutes t)
    have he : (loop G).map f ((loop G).map (i A) g) = (loop G).map (i B) g := by
      rw [← hi, Functor.map_comp]
      rfl
    change translate ((loop G).map (i B) g) (mapGrassmannian G f x) =
      mapGrassmannian G f (translate ((loop G).map (i A) g) x)
    erw [map_translate, he]

/-- Left loop translation on the Grassmannian, compatible with base change and cosets. -/
theorem frameTranslation : FrameTranslationStatement.{u} := by
  intro k G
  exact ⟨fun _ g h x => ⟨translate_one x, translate_mul g h x, fun f => map_translate f g x⟩,
    fun _ g h => translate_ofCoset g h, fun g => ⟨translateNat g, fun _ _ => rfl⟩⟩

end Langlands.GroupScheme.Loop
