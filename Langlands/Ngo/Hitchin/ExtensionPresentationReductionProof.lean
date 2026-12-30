import Langlands.Ngo.Hitchin.ExtensionPresentationReduction
import Langlands.Ngo.Hitchin.BunAlongLifting
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # Extending a smooth bundle presentation from the three geometric inputs -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.Stacks
open Langlands.CategoryTheory.PseudofunctorPointFiber

namespace Langlands.Ngo.Hitchin

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace BunAlong

variable {k : Type u} [Field k] (X : Over (Spec (.of k)))
  {J K : GroupScheme X.left} {U T : Over (Spec (.of k))}

/-- The chart need not be assumed locally of finite type. Spreading its
restriction to each affine open makes the open immersion factor through a
scheme locally of finite type over the field. -/
lemma chart_lft [IsProper X.hom] [IsAffineHom J.X.hom] [Smooth J.X.hom]
    (hsp : BunSpreadingStatement.{u}) (P : Bun X J U)
    (hP : IsSmoothSurjectivePresentation (bunStack X J) (obj X J P)) :
    LocallyOfFiniteType U.hom := by
  rw [IsZariskiLocalAtSource.iff_of_openCover (P := @LocallyOfFiniteType) U.left.affineCover]
  intro n
  let W := Over.mk (X := Spec (.of k)) (U.left.affineCover.f n ≫ U.hom)
  let j : W ⟶ U := Over.homMk (U.left.affineCover.f n) rfl
  have : IsAffine W.left := inferInstanceAs (IsAffine (U.left.affineCover.X n))
  obtain ⟨V, f, R, hV, ⟨e⟩⟩ := hsp X J W (res X J j P)
  obtain ⟨Y, ⟨d⟩, hY, _⟩ := hP V (obj X J R)
  obtain ⟨g, p, hg⟩ := PresentationFiber.factor d j f
    ((bunStackEquivalence X J W).functor.mapIso e)
  have hc : LocallyOfFiniteType (g.left ≫ p.left) := by
    change LocallyOfFiniteType (g ≫ p).left
    rw [hg]
    exact inferInstanceAs (LocallyOfFiniteType (U.left.affineCover.f n))
  have := locallyOfFiniteType_of_comp g.left p.left
  change LocallyOfFiniteType W.hom
  rw [← Over.w g]
  change LocallyOfFiniteType (g.left ≫ Y.hom ≫ V.hom)
  infer_instance

lemma represented [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom]
    [IsAffineHom K.X.hom] [Smooth K.X.hom] [LocallyOfFiniteType U.hom]
    (hd : BunSchemeDiagonalStatement.{u}) (Q : Bun X K U)
    (η : (bunStack X K).obj (.mk (op T))) :
    ∃ Y : Over T.left, Nonempty ((AlgebraicSpace.schemeYoneda T.left).obj Y ≅
      pointFiberPresheaf (bunStack X K) (obj X K Q) η) ∧ LocallyOfFinitePresentation Y.hom := by
  let F := bunStack X K
  obtain ⟨I, ⟨e⟩, hI⟩ := hd X K (U ⨯ T)
    ((F.map (prod.fst : U ⨯ T ⟶ U).op.toLoc).toFunctor.obj (obj X K Q))
    ((F.map (prod.snd : U ⨯ T ⟶ T).op.toLoc).toFunctor.obj η)
  have hprod : IsPullback (prod.fst : U ⨯ T ⟶ U).left
      (prod.snd : U ⨯ T ⟶ T).left U.hom T.hom :=
    Over.isPullback_of_binaryFan_isLimit
      (BinaryFan.mk (prod.fst : U ⨯ T ⟶ U) (prod.snd : U ⨯ T ⟶ T)) (prodIsProd U T)
  have : LocallyOfFinitePresentation (prod.snd : U ⨯ T ⟶ T).left :=
    MorphismProperty.of_isPullback hprod inferInstance
  refine ⟨pointFiberScheme I, ⟨pointFiberSchemeIso (bunStack X K) (obj X K Q) η e⟩, ?_⟩
  change LocallyOfFinitePresentation (I.hom ≫ (prod.snd : U ⨯ T ⟶ T).left)
  infer_instance

/-- The source presentation supplies a point after a further surjective
base change of the geometric test. -/
lemma surjective [Smooth K.X.hom] {i : J ⟶ K} {P : Bun X J U} {Q : Bun X K U}
    (a : maps X i P Q)
    (hP : IsSmoothSurjectivePresentation (bunStack X J) (obj X J P))
    (hl : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (c : Spec (.of Ω) ⟶ Spec (.of k))
      (R : Bun X K (Over.mk c)), ∃ A : Bun X J (Over.mk c), Nonempty (maps X i A R))
    (η : (bunStack X K).obj (.mk (op T))) {Y : Over T.left}
    (d : (AlgebraicSpace.schemeYoneda T.left).obj Y ≅
      pointFiberPresheaf (bunStack X K) (obj X K Q) η) : Surjective Y.hom := by
  constructor
  intro t
  let Ω := AlgebraicClosure (T.left.residueField t)
  let l : T.left.residueField t ⟶ CommRingCat.of Ω :=
    CommRingCat.ofHom (algebraMap (T.left.residueField t) Ω)
  let y := Spec.map l ≫ T.left.fromSpecResidueField t
  let S := Over.mk (X := Spec (.of k)) (y ≫ T.hom)
  let b : S ⟶ T := Over.homMk y rfl
  let R : Bun X K S := (bunStackEquivalence X K S).inverse.obj
    (((bunStack X K).map b.op.toLoc).toFunctor.obj η)
  obtain ⟨A, ⟨v⟩⟩ := hl Ω S.hom R
  obtain ⟨W, ⟨e⟩, _, hw⟩ := hP S (obj X J A)
  let Z := S.iteratedSliceBackward.obj W
  let z : Points (bunStack X J) (obj X J P) (obj X J A) Z :=
    (PresentationFiber.rep e).homEquiv (𝟙 Z)
  obtain ⟨f, _⟩ := compare (baseMap a z.1) (baseMap v Z.hom) z.2
  let c := PresentationFiber.compIso (bunStack X K) Z.hom b (Z.hom ≫ b) rfl η
  let x : Points (bunStack X K) (obj X K Q) η (Over.mk (Z.hom ≫ b)) :=
    ⟨z.1, f ≪≫ c.symm⟩
  let g : Over.mk (Z.hom ≫ b) ⟶ T.iteratedSliceBackward.obj Y :=
    (PresentationFiber.rep d).homEquiv.symm x
  have hg : g.left.left ≫ Y.hom = W.hom ≫ y := congrArg CommaMorphism.left (Over.w g)
  obtain ⟨w, _⟩ := W.hom.surjective (IsLocalRing.closedPoint Ω)
  refine ⟨g.left.left w, ?_⟩
  refine (congrArg (fun u : W.left ⟶ T.left => u w) hg).trans ?_
  exact T.left.fromSpecResidueField_apply t _

end BunAlong

/-- The diagonal, spreading and lifting of reductions supply the three
geometric inputs for extension of the chart. -/
theorem extensionPresentationReduction : ExtensionPresentationReductionStatement.{u} := by
  intro hd hsp hl k _ X _ _ J K _ _ _ _ i hi hs hg U P Q ha hP T η
  obtain ⟨a⟩ := ha
  let φ := CommGroupScheme.groupHom i
  have : LocallyOfFiniteType U.hom := BunAlong.chart_lft X hsp P hP
  obtain ⟨Y, ⟨d⟩, hY⟩ := BunAlong.represented X hd Q η
  refine ⟨Y, ⟨d⟩, PresentationFiber.smooth_of_lifts d ?_,
    BunAlong.surjective X (i := φ) a hP hg η d⟩
  exact BunAlong.lifts X φ hi hs a hP hl

end Langlands.Ngo.Hitchin
