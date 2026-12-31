import Langlands.Ngo.Hitchin.ResidualComparison
import Langlands.Ngo.Hitchin.ResidualFamily

/-! # Proper families of representatives for the residual quotient -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry CategoryTheory.Limits Opposite
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open Langlands.AlgebraicGeometry.Stacks Langlands.AlgebraicGeometry.Stacks.PointGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin.DiscProduct
open FamilyDisc

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 170000
set_option maxHeartbeats 3400000

open QuotientObject (orbitAt)

namespace ResidualProduct

variable {S : Scheme.{u}} (R : ResidualProduct S) {U V : Over S}
  [ModObj R.frames.X R.framed.X]
  (hm : ∀ {T : Over S} (m : T ⟶ R.frames.X) (z : T ⟶ R.framed.X),
    m • z = (m ≫ R.marking) * z)
  [Flat R.group.X.hom] [LocallyOfFinitePresentation R.group.X.hom]
  [Flat R.frames.X.hom] [LocallyOfFinitePresentation R.frames.X.hom]
  [IsAffineHom R.frames.X.hom] [IsAffineHom R.group.X.hom]

include hm in
/-- Pair a family in the local quotient scheme with a family in the
quotient by frames, keeping the two parameter schemes independent. -/
theorem exists_productFamily (y : U ⟶ R.localSpace)
    (A : Obj (QuotientObject.quotient R.frames R.framed.X) V) :
    ∃ M : Obj R.quotient (familyProduct U V), ∀ {T : Over S} (i : T ⟶ U) (j : T ⟶ V)
      (z : T ⟶ R.framed.X), Nonempty (pull j A ≅ orbitAt R.frames R.framed.X z) →
      Nonempty (pull (pairPoint U V i j) M ≅ R.point (i ≫ y) z) := by
  let l : familyProduct U V ⟶ U := Over.homMk (pullback.fst U.hom V.hom) pullback.condition
  let r : familyProduct U V ⟶ V := Over.homMk (pullback.snd U.hom V.hom) rfl
  obtain ⟨M, hM⟩ := R.exists_family hm (l ≫ y) (pull r A)
  refine ⟨M, ?_⟩
  rintro T i j z ⟨e⟩
  have hl : pairPoint U V i j ≫ l = i := Over.OverMorphism.ext (pullback.lift_fst _ _ _)
  have hr : pairPoint U V i j ≫ r = j := Over.OverMorphism.ext (pullback.lift_snd _ _ _)
  have a := (cmp r (pairPoint U V i j) A).symm
  rw [hr] at a
  have h := hM _ z ⟨a ≪≫ e⟩
  rwa [← Category.assoc, hl] at h

end ResidualProduct

variable {k : Type u} [Field k] [PerfectField k] (X : Over (Spec (CommRingCat.of k)))
  [SmoothOfRelativeDimension 1 X.hom] [IsSeparated X.hom]
  (Ω : Type u) [Field Ω] [Algebra k Ω]
  (s : Finset X.left) (δ : ∀ x : s, Coordinate X x)
  (hs : ∀ x : s, IsClosed ({x.val} : Set X.left)) {C : Over X.left}
  (a : Parameter X C (test (CommAlgCat.of k Ω)))
  {G : GroupScheme X.left} {V : Over X.left} [b : ModObj G.X V]
  (χ : V ⟶ C) (h : HiggsPair.Invariant G χ) [IsAffineHom G.X.hom] [Flat G.X.hom]
  [LocallyOfFinitePresentation G.X.hom] [IsAffineHom χ.left]
  (P : HiggsFiber X a χ h) {J : CommGroupScheme C.left}
  [IsAffineHom J.X.hom] [Flat J.X.hom] [LocallyOfFinitePresentation J.X.hom]
  (E : StabilizerEvaluation (G := G) b χ J.toGrp)

attribute [local instance] TwistBaseChange.action


variable (q : ReferenceSections X (CommAlgCat.of k Ω) s δ a χ h P) (O : V.left.Opens)

namespace LoopQuotient

variable {X Ω s δ hs a χ h P E q O}
  {B : ResidualProduct (Spec (CommRingCat.of Ω))}
  [Flat B.group.X.hom] [LocallyOfFinitePresentation B.group.X.hom]
  (D : LoopQuotient X (CommAlgCat.of k Ω) s δ a χ h P E q O B
    (Over.mk (𝟙 (Spec (CommRingCat.of Ω)))))
  (F : B.FrameModel (Over.mk (𝟙 (Spec (CommRingCat.of Ω)))) (centralizer X J a).toGrp)
  (gluing : ∀ l : LoopPicard X (CommAlgCat.of k Ω) s δ a J,
    Nonempty (F.obj (D.project l ≫ B.glue) ≅ loopGlue X (CommAlgCat.of k Ω) s δ hs a χ h P E q O l))

variable [IsAlgClosed Ω] {rs : C.left.Opens} (he : E.IsGerbePresentation O)
  (hu : χ.left ⁻¹ᵁ rs ≤ O) (hi : Set.range ((away X (CommAlgCat.of k Ω) s hs).hom ≫ a.left) ⊆ rs)
  (ht : PunctureSections X (CommAlgCat.of k Ω) s δ a J)

  [ModObj B.frames.X B.framed.X]
  (hm : ∀ {T : Over (Spec (CommRingCat.of Ω))} (m : T ⟶ B.frames.X) (z : T ⟶ B.framed.X),
    m • z = (m ≫ B.marking) * z)
  [Flat B.frames.X.hom] [LocallyOfFinitePresentation B.frames.X.hom]
  [IsAffineHom B.frames.X.hom] [IsAffineHom B.group.X.hom]

open private pairIso from Langlands.Ngo.Hitchin.ResidualPoints

include hm in
/-- A bounded local family mapping to the local quotient, and a bounded
unframed family realizing the global torsors, give a proper parameter scheme
of representatives for the residual product. -/
def representatives (K : LoopBounds X Ω s δ hs a χ h P E q O)
    (y : K.localScheme ⟶ B.localSpace) (hy : ∀ i, i ≫ y = D.reduce (K.localPoint i))
    (A : Obj (QuotientObject.quotient B.frames B.framed.X) K.globalScheme)
    (hA : ∀ j, ∃ z, Nonempty (pull j A ≅ orbitAt B.frames B.framed.X z) ∧
      Nonempty (F.obj z ≅ K.globalPoint j)) :
    (D.quotientPoints F gluing he hu hi ht).Representatives := by
  let w := B.exists_productFamily hm y A
  refine K.representatives he hu hi ht _ w.choose ?_
  intro i j
  obtain ⟨z, hz, ⟨e⟩⟩ := hA j
  obtain ⟨a⟩ := w.choose_spec i j z hz
  rw [hy] at a
  let := B.action
  exact ⟨a ≪≫ pairIso B.group B.space (F.changeFrame _ z (F.lift (K.globalPoint j))
    (e.hom ≫ (F.liftIso (K.globalPoint j)).inv))⟩

end LoopQuotient
end Langlands.Ngo.Hitchin.DiscProduct
