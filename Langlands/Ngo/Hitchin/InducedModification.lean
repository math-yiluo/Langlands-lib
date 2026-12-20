import Langlands.Ngo.Hitchin.IdealFrames
import Langlands.Ngo.Hitchin.InducedRelations
import Langlands.Ngo.Hitchin.MarkedClassExtension
import WeilConjectures.Mathlib.AlgebraicGeometry.IdealSheaf.Invertible

/-! # The component of a point modification by induced units -/

noncomputable section
universe u v w t
open CategoryTheory AlgebraicGeometry TopologicalSpace Representation
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

/-- Restriction of a multiplicative torsor transports the change of frame
on the pulled back overlap to the corresponding unit downstairs. -/
theorem UnitTorsorEquivalence.modification {X Y : Scheme.{u}} {p : X ⟶ Y}
    {J : CommGroupScheme Y} {E : UnitRestriction p J} (F : UnitTorsorEquivalence E)
    {U D K : Over Y} {i : K ⟶ U} {j : K ⟶ D} {g : K ⟶ J.X} {P : GmTorsor X}
    (h : IsModification ((Over.pullback p).map i) ((Over.pullback p).map j)
      (E.gmPoints K g) P) : IsModification i j g (F.equiv.functor.obj P) := by
  obtain ⟨s, r, h⟩ := h
  refine ⟨(F.points P U).symm s, (F.points P D).symm r, (F.points P K).injective ?_⟩
  rw [F.restrict, F.scalar, F.restrict, Equiv.apply_symm_apply, Equiv.apply_symm_apply, h]

/-- A unit on the pulled back overlap which comes from an equation of
a single reduced closed point on the cover, disjoint from the open piece. -/
def UnitRestriction.IsPointParameter {X Y : Scheme.{u}} {p : X ⟶ Y}
    {J : CommGroupScheme Y} (E : UnitRestriction p J) (Q : ModificationSquare Y)
    (g : Q.K ⟶ J.X) : Prop :=
  ∃ (x : X) (hx : IsClosed {x}) (t : Γ(((Over.pullback p).obj Q.D).left, ⊤)),
    let I := Scheme.IdealSheafData.vanishingIdeal (X := X) ⟨{x}, hx⟩
    I.comap ((Over.pullback p).obj Q.U).hom = ⊤ ∧
    I.comap ((Over.pullback p).obj Q.D).hom = .ofIdealTop (Ideal.span {t}) ∧
    (E.points Q.K g : Γ(((Over.pullback p).obj Q.K).left, ⊤)) =
      ((Over.pullback p).map Q.j).left.appTop t

variable {k : Type u} [Field k] [IsAlgClosed k] {Z Y : Over (Spec (.of k))}
  [IsIntegral Z.left] [IsProper Z.hom] [SmoothOfRelativeDimension 1 Z.hom]

namespace Multidegree

/-- On the entire smooth integral curve a reduced closed point gives
an invertible ideal of degree `-1`. -/
theorem integralDegree_point (Z : Over (Spec (.of k))) [IsIntegral Z.left] [IsProper Z.hom]
    [SmoothOfRelativeDimension 1 Z.hom] (x : Z.left) (hx : IsClosed {x}) :
    ∃ h : (Scheme.IdealSheafData.vanishingIdeal (X := Z.left) ⟨{x}, hx⟩).IsInvertible,
      integralDegree Z (lineClass Z (idealClass h)) = -1 := by
  have hd : topologicalKrullDim Z.left ≤ 1 := by
    exact_mod_cast topologicalKrullDim_le_of_smoothOfRelativeDimension Z.hom 1
  have : IsProper (𝟙 Z.left ≫ Z.hom) := by rw [Category.id_comp]; infer_instance
  have : SmoothOfRelativeDimension 1 (𝟙 Z.left ≫ Z.hom) := by rw [Category.id_comp]; infer_instance
  let a := chartClass Z (𝟙 Z.left) hd ⊤ (by simp)
  obtain ⟨h, he⟩ := a.point x (by simp) ⟨x, rfl⟩ hx
  exact ⟨h, by rw [he]; exact a.degree⟩

end Multidegree

namespace UnitRestriction
open Multidegree

variable (p : Z ⟶ Y) [IsFinite p.left] [Flat p.left] [LocallyOfFinitePresentation p.left]
  {J : CommGroupScheme Y.left} [IsAffineHom J.X.hom] [Smooth J.X.hom]
  (E : UnitRestriction p.left J)

/-- The coordinate in which modification by a local parameter gives `1`.
The second frame is the parameter times the first, giving the ideal line. -/
def modificationDegree : picardComponents Y J ≃+ ℤ :=
  (E.degree p).trans (AddEquiv.neg ℤ)

theorem modificationDegree_deckMap (i : Z.left ⟶ Z.left) [IsIso i] (hi : i ≫ p.left = p.left)
    (x : picardComponents Y J) :
    E.modificationDegree p (picardComponentsMap Y (E.deckMap i hi) x) =
      E.modificationDegree p x :=
  congrArg Neg.neg (E.degree_deckMap p i hi x)

/-- A parameter of one point upstairs produces a torsor of modification degree one. -/
theorem point_modification {Q : ModificationSquare Y.left} {g : Q.K ⟶ J.X}
    (hg : E.IsPointParameter Q g) :
    ∃ P : FppfTorsor J.toGrp, IsModification Q.i Q.j g P ∧
      E.modificationDegree p (picardClass Y J P) = 1 := by
  obtain ⟨x, hx, t, hU, hD, ht⟩ := hg
  obtain ⟨hI, hc⟩ := integralDegree_point Z x hx
  let F := (unitTorsorStatement p.left J E).some
  let L := GmFrame.gmFrameEquivalence.{u}
  refine ⟨(F.lines L).functor.obj (idealLine hI), ?_, ?_⟩
  · have : Flat ((Over.pullback p.left).obj Q.D).hom :=
      MorphismProperty.pullback_snd (P := @Flat) _ _ (inferInstance : Flat Q.D.hom)
    apply F.modification
    apply ideal_modification hI L _ _ hU (hI.comap_of_flat _) t hD
    simpa only [gmPoints, MulEquiv.trans_apply, MulEquiv.apply_symm_apply] using ht
  · change -integralDegree Z (E.components p unitTorsorStatement L
      (picardClass Y J ((F.lines L).functor.obj (idealLine hI)))) = 1
    dsimp only [F]
    rw [components_lines, idealLine_class, hc, neg_neg]

variable {I : Type v} [Fintype I] {N : Type w} [AddCommGroup N]
  {Γ : Type t} [Group Γ] [Fintype Γ] {K W H : CommGroupScheme Y.left}
  [IsAffineHom K.X.hom] [Smooth K.X.hom] [IsAffineHom W.X.hom] [Smooth W.X.hom]
  [IsAffineHom H.X.hom] [Smooth H.X.hom]
  (D : PowerCoordinates J K I) (b : Module.Basis I ℤ N)
  (C : PowerCoordinates K W Γ) (ρ : Representation ℤ Γ N)
  (i : Γ → (Z.left ⟶ Z.left)) [∀ g, IsIso (i g)] (hi : ∀ g, i g ≫ p.left = p.left)

/-- Degree relations with the sign fixed by the frame convention. -/
def modificationRelations :
    DegreeRelations Y ρ (D.differences b C ρ fun g => E.deckMap (i g) (hi g)) :=
  D.degreeRelations (E.modificationDegree p) b C ρ _
    (fun g => E.modificationDegree_deckMap p (i g) (hi g))

/-- A single lifted point and a cocharacter compute the class of any torsor
with the resulting transition after extension to `H`. -/
theorem class_column (q : K ⟶ H) (n : N)
    {Q : ModificationSquare Y.left} {g : Q.K ⟶ J.X} (hg : E.IsPointParameter Q g)
    {P : FppfTorsor H.toGrp}
    (hP : IsModification Q.i Q.j (g ≫ (CommGroupScheme.groupHom (D.column b n ≫ q)).hom.hom) P) :
    picardClass Y H P = picardComponentsMap Y q ((D.latticeDegree (E.modificationDegree p) b).symm n) := by
  obtain ⟨R, hR, hdeg⟩ := E.point_modification p hg
  rw [class_map_modification Y (D.column b n ≫ q) Q g hR hP, picardComponentsMap_comp]
  apply congrArg (picardComponentsMap Y q)
  apply (D.latticeDegree (E.modificationDegree p) b).injective
  rw [D.latticeDegree_column, hdeg, one_zsmul, AddEquiv.apply_symm_apply]

/-- For a right exact presentation by simultaneous deck and lattice
differences the class of this transition is the image of `n` in coinvariants. -/
theorem class_projection (q : K ⟶ H)
    (he : (picardComponentsMap Y q).ker =
      (picardComponentsMap Y (D.differences b C ρ fun g => E.deckMap (i g) (hi g))).range)
    (hs : Function.Surjective (picardComponentsMap Y q)) (n : N)
    {Q : ModificationSquare Y.left} {g : Q.K ⟶ J.X} (hg : E.IsPointParameter Q g)
    {P : FppfTorsor H.toGrp}
    (hP : IsModification Q.i Q.j (g ≫ (CommGroupScheme.groupHom (D.column b n ≫ q)).hom.hom) P) :
    picardClass Y H P = cocharacterProjection
      ((E.modificationRelations p D b C ρ i hi).equiv he hs) n := by
  let R := E.modificationRelations p D b C ρ i hi
  rw [E.class_column p D b q n hg hP]
  change picardComponentsMap Y q (R.degree.symm n) = cocharacterProjection (R.equiv he hs) n
  rw [← R.projection he hs, AddEquiv.apply_symm_apply]

end UnitRestriction
end Langlands.Ngo.Hitchin
