import Langlands.Endoscopy.Weighted.FramedLoopClasses
import Langlands.Endoscopy.Weighted.DiscOrbitCoordinates
import Langlands.Ngo.Hitchin.RigidifiedRepresentation

/-! # Marking a loop product by a section of the centralizer torsor -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.LoopPresentation
open _root_.CategoryTheory _root_.AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open Langlands.Ngo.Hitchin Langlands.Ngo.Hitchin.DiscProduct
open scoped CategoryTheory.MonObj CategoryTheory.Obj
universe u v w s t r d
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 13000

section Change
variable {S : Scheme.{u}} {H : GroupScheme S} [IsCommMonObj H.X] [IsAffineHom H.X.hom]
    [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom]

/-- Transpose the global comparison of a loop with a difference of torsors
into the comparison on which to test the mark. -/
def transposeChange (P Q G : FppfTorsor H) :
    (G ≅ (tensorTorsors Q.inverse P).Q) ≃ ((tensorTorsors Q G).Q ⟶ P) :=
  (Groupoid.isoEquivHom _ _).trans ((tensorEquivalence Q).toAdjunction.homEquiv G P).symm
end Change

variable {B : Scheme.{u}} {X : Over B} {A : Over B} {C : Over X.left}
    {J : CommGroupScheme C.left} {a : Parameter X C A} {x : A ⟶ X}
    (R : RigidifiedRepresentation X J a x) (W : Over A.left)
    {T : Type v} [Category.{w} T] {M : Type s} {Z : Type t}
local notation "c₀" => testParameter X a W
local notation "y₀" => testProjection A W ≫ x
local notation "P₀" => Picard X J c₀
local notation "U₀" => rigidifiedFiber X J a x W
local notation "H₀" => CommGroupScheme.toGrp (centralizer X J c₀)
local notation "D₀" => markedTest X y₀

variable (L : LoopPresentation.{v,w,s,u+1,t,r} T M (Picard X J (testParameter X a W)) Z)
    (F : T ⥤ Type d)
    [IsAffineHom J.X.hom] [Flat J.X.hom] [LocallyOfFinitePresentation J.X.hom]

local instance : IsAffineHom (H₀).X.hom :=
  MorphismProperty.pullback_snd (P := @IsAffineHom) J.X.hom (c₀).left inferInstance
local instance : Flat (H₀).X.hom :=
  inferInstanceAs (Flat (Limits.pullback.snd J.X.hom (c₀).left))
local instance : LocallyOfFinitePresentation (H₀).X.hom :=
  inferInstanceAs (LocallyOfFinitePresentation (Limits.pullback.snd J.X.hom (c₀).left))

/-- The open frame on each glued torsor and the evaluation rule on arrows.
In the disc product the change equivalence is the identity on the loop's
comparison with the difference torsor. -/
structure TorsorCharts (g : Z → P₀) where
  sectionAt : ∀ z, D₀ ⟶ (g z).X
  chart : ∀ (m : M) (P : P₀), (D₀ ⟶ P.X) ≃ F.obj (L.pair m P)
  comparison : ∀ z P Q, L.Change z P Q ≃ (g z ≅ (tensorTorsors Q.inverse P).Q)
  evaluation : ∀ (m n : M) (P Q : U₀) (z : Z) (h : L.move z m = n)
    (i : L.Change z P.torsor Q.torsor),
    F.map (L.arrows _ _ _ _ ⟨⟨z,h⟩,i⟩) (chart m P.torsor P.frame) = chart n Q.torsor Q.frame ↔
      (Q.product (⟨g z,sectionAt z⟩ : U₀) (tensorTorsors Q.torsor (g z))).frame ≫
        (transposeChange _ _ _ (comparison z _ _ i)).iso.hom = P.frame

namespace TorsorCharts
variable {W L F} {g : Z → Picard X J (testParameter X a W)} (D : TorsorCharts (x := x) W L F g)

/-- Retain the point over the mark when gluing a local tuple. -/
def framed (z : Z) : U₀ := ⟨g z,D.sectionAt z⟩

/-- For a fixed loop, preserving the mark is equivalent to a product equation
in the representing group, with the target global factor on the right. -/
theorem comparison_iff (m n : M) (P Q : U₀) (z : Z) (h : L.move z m = n) :
    (∃ i : L.Change z P.torsor Q.torsor,
      F.map (L.arrows m n _ _ ⟨⟨z,h⟩,i⟩) (D.chart m P.torsor P.frame) =
        D.chart n Q.torsor Q.frame) ↔ R.point P = R.point Q * R.point (D.framed z) := by
  let V := Q.product (D.framed z) (tensorTorsors Q.torsor (g z))
  let e : L.Change z P.torsor Q.torsor ≃ (V.torsor ⟶ P.torsor) :=
    (D.comparison z _ _).trans (transposeChange _ _ _)
  rw [← R.point_product Q (D.framed z) (tensorTorsors Q.torsor (g z)), eq_comm,
    R.point_eq_iff, Groupoid.isIsomorphic_iff_nonempty_hom]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨⟨e i,(D.evaluation m n P Q z h i).mp hi⟩⟩
  · rintro ⟨f⟩
    obtain ⟨i,hi⟩ := e.surjective f.torsorMap
    refine ⟨i,(D.evaluation m n P Q z h i).mpr ?_⟩
    change V.frame ≫ (e i).iso.hom = P.frame
    rw [hi]
    exact f.comm

/-- Evaluation of the representation supplies the marking on the loop product. -/
def marking : L.Marking F U₀ (W ⟶ R.group.X) where
  forget P := P.torsor
  point := R.point
  onto := R.point_surjective W
  frame m P := D.chart m P.torsor P.frame
  fill m P w := by
    let V : U₀ := ⟨P,(D.chart m P).symm w⟩
    refine ⟨V,⟨Functor.Elements.isoMk (Iso.refl _) ?_⟩⟩
    change F.map (𝟙 (L.pair m P)) w = D.chart m P ((D.chart m P).symm w)
    rw [F.map_id, Equiv.apply_symm_apply]
    rfl
  glue z := R.point (D.framed z)
  change := D.comparison_iff R

end TorsorCharts
end Langlands.Endoscopy.Weighted.LoopPresentation
