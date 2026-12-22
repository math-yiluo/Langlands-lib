import Langlands.Ngo.Hitchin.ReductionLifting

/-! # Trivialized reductions and sections of the target -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

namespace Langlands.Ngo.Hitchin.PicardKernelRepresentation

variable {k : Type u} [Field k] {X : Over (Spec (.of k))} {J K : CommGroupScheme X.left}
  {j : J ⟶ K} (R : PicardKernelRepresentation X j) {S T : Over (Spec (.of k))}

/-- A section of the underlying torsor evaluates the trivialization of its extension. -/
def evaluation (D : picardKernelFiber X j T)
    (s : Over.mk (𝟙 (family X T).left) ⟶ (underlying D).X) : family X T ⟶ K.X := by
  let _ := kernelAction X j
  let _ := TwistBaseChange.action (family X T).hom J.toGrp K.X
  let y := s ≫ D.a.hom
  refine Over.homMk (y.left ≫ Limits.pullback.fst K.X.hom (family X T).hom) ?_
  rw [Category.assoc,Limits.pullback.condition,← Category.assoc]
  have hy : y.left ≫ Limits.pullback.snd K.X.hom (family X T).hom = 𝟙 _ := Over.w y
  rw [hy]
  exact Category.id_comp _

/-- The evaluated section of the target determines the reduction up to isomorphism. -/
theorem point_eq_of_evaluation [Smooth J.X.hom] (D E : picardKernelFiber X j T)
    (s : Over.mk (𝟙 (family X T).left) ⟶ (underlying D).X)
    (t : Over.mk (𝟙 (family X T).left) ⟶ (underlying E).X)
    (h : evaluation D s = evaluation E t) : R.point D = R.point E := by
  let _ := kernelAction X j
  let _ := TwistBaseChange.action (family X T).hom J.toGrp K.X
  let G := (baseChange (family X T).hom).obj J.toGrp
  have : Smooth G.X.hom := MorphismProperty.pullback_snd (P := @Smooth) J.X.hom
    (family X T).hom ‹Smooth J.X.hom›
  have hy : s ≫ D.a.hom = t ≫ E.a.hom := by
    apply Over.OverMorphism.ext
    apply Limits.pullback.hom_ext
    · exact congrArg Over.Hom.left h
    · exact (Over.w _).trans (Over.w _).symm
  let i := D.P.ofSection s
  let l := E.P.ofSection t
  have he : i.iso.hom ≫ D.a.hom = l.iso.hom ≫ E.a.hom := by
    change D.P.orbitMap s ≫ D.a.hom = E.P.orbitMap t ≫ E.a.hom
    rw [orbitMap,orbitMap,D.a.equivariant,E.a.equivariant,Category.assoc,Category.assoc,hy]
  let m : D ⟶ E := ⟨i.symm ≫ l, by
    change (i.iso.inv ≫ l.iso.hom) ≫ E.a.hom = D.a.hom
    rw [Category.assoc, ← he, Iso.inv_hom_id_assoc]⟩
  exact (R.point_eq_iff D E).mpr ⟨asIso m⟩

/-- Restricting a trivialized reduction pulls back the evaluated section. -/
theorem restrict_evaluation (D : picardKernelFiber X j T)
    (s : Over.mk (𝟙 (family X T).left) ⟶ (underlying D).X) (f : S ⟶ T) :
    ∃ (E : picardKernelFiber X j S) (t : Over.mk (𝟙 (family X S).left) ⟶ (underlying E).X),
      R.point E = f ≫ R.point D ∧ evaluation E t = (Over.pullback X.hom).map f ≫ evaluation D s := by
  let _ := kernelAction X j
  let _ := TwistBaseChange.action (family X T).hom J.toGrp K.X
  let _ := TwistBaseChange.action (family X S).hom J.toGrp K.X
  let b := (Over.pullback X.hom).map f
  let E := QuotientObject.restrict J.toGrp K.X b D
  let t : Over.mk (𝟙 (family X S).left) ⟶ (underlying E).X :=
    Over.homMk (Limits.pullback.lift (b.left ≫ s.left) (𝟙 _) (by
      change (b.left ≫ s.left) ≫ (underlying D).X.hom = 𝟙 _ ≫ b.left
      rw [Category.assoc, Over.w, Category.id_comp]
      exact Category.comp_id _)) (Limits.pullback.lift_snd _ _ _)
  refine ⟨E, t, congrArg ULift.down (R.represents.hom.naturality_apply f.op (Quotient.mk _ D)), ?_⟩
  have ht : t.left ≫ FppfTorsor.projection J.toGrp b D.P = b.left ≫ s.left :=
    Limits.pullback.lift_fst _ _ _
  apply Over.OverMorphism.ext
  change (t.left ≫ E.a.hom.left) ≫ Limits.pullback.fst K.X.hom (family X S).hom =
    b.left ≫ (s.left ≫ D.a.hom.left) ≫ Limits.pullback.fst K.X.hom (family X T).hom
  have h := QuotientObject.restrict_fst J.toGrp K.X b D
  rw [Category.assoc]
  erw [h, ← Category.assoc, ht, Category.assoc]

/-- Every target section occurs by evaluating a reduction of the trivial bundle. -/
theorem exists_evaluation [Smooth J.X.hom] (j : J ⟶ K)
    (P : UnframedPicardRepresentation X J) (g : family X T ⟶ K.X) :
    ∃ (D : picardKernelFiber X j T) (s : Over.mk (𝟙 (family X T).left) ⟶ (underlying D).X),
      P.point (underlying D) = 1 ∧ evaluation D s = g := by
  let _ := kernelAction X j
  let _ := TwistBaseChange.action (family X T).hom J.toGrp K.X
  let G := (baseChange (family X T).hom).obj J.toGrp
  have : Smooth G.X.hom := MorphismProperty.pullback_snd (P := @Smooth) J.X.hom
    (family X T).hom ‹Smooth J.X.hom›
  let W := (Over.pullback (family X T).hom).obj K.X
  let y : Over.mk (𝟙 (family X T).left) ⟶ W := Over.homMk
    (Limits.pullback.lift g.left (𝟙 _) ((Over.w g).trans (Category.id_comp _).symm))
    (Limits.pullback.lift_snd _ _ _)
  let a : G.X ⟶ W := (𝟙 G.X) • (toUnit G.X ≫ y)
  have ha : ∀ {Z : Over (family X T).left} (v : Z ⟶ G.X),
      v ≫ a = v • (toUnit Z ≫ y) := by
    intro Z v
    unfold a
    rw [ModObj.comp_smul, Category.comp_id, ← Category.assoc, comp_toUnit]
  let D : picardKernelFiber X j T := ⟨trivial G, a, by
    intro Z h x
    change (h * (show _ ⟶ G.X from x)) ≫ a = h • (x ≫ a)
    rw [ha, ha, mul_smul]⟩
  let s : Over.mk (𝟙 (family X T).left) ⟶ G.X := 1
  refine ⟨D,s,P.point_trivial (T := T),?_⟩
  have hs : s ≫ a = y := by
    rw [ha, show s = 1 from rfl, one_smul, show toUnit (Over.mk (𝟙 (family X T).left)) = 𝟙 _
      from toUnit_unique _ _, Category.id_comp]
  apply Over.OverMorphism.ext
  change (s ≫ a).left ≫ Limits.pullback.fst K.X.hom (family X T).hom = _
  rw [hs]
  exact Limits.pullback.lift_fst _ _ _

end Langlands.Ngo.Hitchin.PicardKernelRepresentation
