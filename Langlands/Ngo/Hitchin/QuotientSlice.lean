import Langlands.Ngo.Hitchin.QuotientOrbitFiber
import Langlands.Ngo.Hitchin.FrameEtaleAtlas
import Langlands.GroupScheme.TorsorQuotientAlgebraicProof

/-! # Restricting the chart of a quotient to a transverse scheme -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.AlgebraicGeometry.Stacks
open Langlands.AlgebraicGeometry.AlgebraicSpace (schemeYoneda)
open Langlands.CategoryTheory.PseudofunctorPointFiberAtlasRestriction

namespace Langlands.GroupScheme.FppfTorsor.QuotientObject

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000

open private Langlands.Ngo.Hitchin.RigidifiedRepresentation.etale_of_presentation
  from Langlands.Ngo.Hitchin.FrameEtaleAtlas

private lemma mapPoints_ext {S : Scheme.{u}}
    {A : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u+1,u+1}} {U Z : Over S} {i : U ⟶ Z}
    {ξ : A.obj (.mk (op Z))} {V : Over Z.left}
    {c d : PointFiberPoints A (restrictObj i ξ) ξ V} (ha : c.1 = d.1)
    (he : mapPoints A i ξ ξ (Z.iteratedSliceBackward.obj V) c =
      mapPoints A i ξ ξ (Z.iteratedSliceBackward.obj V) d) : c = d := by
  rcases c with ⟨a, e⟩
  rcases d with ⟨b, f⟩
  change a = b at ha
  subst b
  have h : atlasComparison A i ξ a ≪≫ e = atlasComparison A i ξ a ≪≫ f := by
    simpa only [mapPoints, Sigma.mk.injEq, heq_eq_eq, true_and] using he
  have : e = f := Iso.ext ((cancel_epi (atlasComparison A i ξ a).hom).mp (congrArg Iso.hom h))
  subst f
  rfl

private def fiberIsoOfPoints {S : Scheme.{u}}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u+1,u+1}} {U Z : Over S}
    {ξ : F.obj (.mk (op U))} {ζ : F.obj (.mk (op Z))} {P : Over Z.left}
    (f : ∀ V : Over Z.left, PointFiberPoints F ξ ζ V → (V ⟶ P))
    (hb : ∀ V, Function.Bijective (f V))
    (hn : ∀ {V V' : Over Z.left} (q : V' ⟶ V) (c : PointFiberPoints F ξ ζ V),
      f V' (Langlands.CategoryTheory.PseudofunctorPointFiber.restrict F ξ ζ
        (Z.iteratedSliceBackward.map q) c) = q ≫ f V c) :
    (schemeYoneda Z.left).obj P ≅ pointFiberPresheaf F ξ ζ :=
  Iso.symm (NatIso.ofComponents
    (fun V => ((Equiv.ofBijective _ (hb V.unop)).trans Equiv.ulift.symm).toIso) (by
      intro V W v
      apply ConcreteCategory.hom_ext
      intro c
      exact congrArg ULift.up (hn v.unop c)))

variable {S : Scheme.{u}} (G : GroupScheme S) (Z : Over S) [ModObj G.X Z]
  {U : Over S} (i : U ⟶ Z)

/-- Translate the given family by the acting group. -/
def sliceOrbit : U ⊗ G.X ⟶ Z := snd U G.X • (fst U G.X ≫ i)

theorem sliceOrbit_apply {W : Over S} (w : W ⟶ U ⊗ G.X) :
    w ≫ sliceOrbit G Z i = (w ≫ snd U G.X) • (w ≫ fst U G.X ≫ i) := by
  rw [sliceOrbit, ModObj.comp_smul]

section Fiber
variable [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] {V V' : Over Z.left}
local notation "F" => quotient G Z
local notation "A" => chart G Z
local notation "B" => restrictObj i (A)
local notation "Y" => Z.iteratedSliceBackward
local notation "res" => Langlands.CategoryTheory.PseudofunctorPointFiber.restrict

private def slicePair (V : Over Z.left) (c : PointFiberPoints F B A V) :
    ((Y).obj V).left ⟶ U ⊗ G.X :=
  lift c.1 (chartLabel G Z V (mapPoints F i A A ((Y).obj V) c))

private lemma slicePair_over (c : PointFiberPoints F B A V) :
    slicePair G Z i V c ≫ sliceOrbit G Z i = ((Y).obj V).hom := by
  rw [sliceOrbit_apply, slicePair, lift_snd, lift_fst_assoc]
  exact chartLabel_smul G Z (mapPoints F i A A ((Y).obj V) c)

private lemma slicePair_injective (V : Over Z.left) : Function.Injective (slicePair G Z i V) := by
  intro c d h
  refine @mapPoints_ext S F U Z i A V c d ?_ ((chartLabel G Z V).injective ?_)
  · have h₁ := congrArg (· ≫ fst U G.X) h
    rw [slicePair, lift_fst, slicePair, lift_fst] at h₁
    exact h₁
  · have h₂ := congrArg (· ≫ snd U G.X) h
    rw [slicePair, lift_snd, slicePair, lift_snd] at h₂
    exact h₂

private lemma slicePair_surjective (w : ((Y).obj V).left ⟶ U ⊗ G.X)
    (hw : w ≫ sliceOrbit G Z i = ((Y).obj V).hom) :
    ∃ c : PointFiberPoints F B A V, slicePair G Z i V c = w := by
  obtain ⟨y, hy⟩ := (chartLabel G Z V).surjective (w ≫ snd U G.X)
  have h := chartLabel_smul G Z y
  rw [hy] at h
  rw [sliceOrbit_apply, ← Category.assoc] at hw
  have ha : (w ≫ fst U G.X) ≫ i = y.1 := (MulAction.injective (w ≫ snd U G.X)) (hw.trans h.symm)
  obtain ⟨c, hc, hc'⟩ := exists_mapPoints_eq («F» := F) (ξ := A) («η» := A) i V y _ ha
  exact ⟨c, by rw [slicePair, hc, hc', hy, ← comp_lift, lift_fst_snd, Category.comp_id]⟩

private def sliceEval (V : Over Z.left) (c : PointFiberPoints F B A V) :
    V ⟶ Over.mk (sliceOrbit G Z i).left :=
  Over.homMk (slicePair G Z i V c).left (congrArg Over.Hom.left (slicePair_over G Z i c))

private theorem sliceEval_bijective (V : Over Z.left) : Function.Bijective (sliceEval G Z i V) := by
  constructor
  · intro c d h
    apply slicePair_injective G Z i V
    have hl := congrArg Over.Hom.left h
    exact Over.OverMorphism.ext hl
  · intro v
    have hv : v.left ≫ (sliceOrbit G Z i).left = V.hom := v.w
    let w : ((Y).obj V).left ⟶ U ⊗ G.X := Over.homMk v.left (by
      change v.left ≫ _ = V.hom ≫ Z.hom
      rw [← hv, Category.assoc, Over.w])
    have hw : w ≫ sliceOrbit G Z i = ((Y).obj V).hom := Over.OverMorphism.ext hv
    obtain ⟨c, hc⟩ := slicePair_surjective G Z i w hw
    have hl := congrArg Over.Hom.left hc
    exact ⟨c, Over.OverMorphism.ext hl⟩

private theorem sliceEval_natural (q : V' ⟶ V) (c : PointFiberPoints F B A V) :
    sliceEval G Z i V' (res F B A ((Y).map q) c) = q ≫ sliceEval G Z i V c := by
  have h : slicePair G Z i V' (res F B A ((Y).map q) c) =
      ((Y).map q).left ≫ slicePair G Z i V c := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [slicePair, lift_fst, Category.assoc, slicePair, lift_fst]
      rfl
    · rw [slicePair, lift_snd, Category.assoc, slicePair, lift_snd,
        mapPoints_restrict, chartLabel_natural]
  have hl := congrArg Over.Hom.left h
  exact Over.OverMorphism.ext hl

/-- The actual point fibre of the restricted chart over the original chart
is represented by the orbit map, with no injectivity condition on `i`. -/
def sliceFiberIso : (schemeYoneda Z.left).obj (Over.mk (sliceOrbit G Z i).left) ≅
    pointFiberPresheaf F B A :=
  @fiberIsoOfPoints S F U Z B A _ (sliceEval G Z i) (sliceEval_bijective G Z i)
    (fun q c => sliceEval_natural G Z i q c)

end Fiber

variable [IsAffineHom G.X.hom] [Smooth G.X.hom]

theorem chart_smoothSurjective : IsSmoothSurjectivePresentation (quotient G Z) (chart G Z) := by
  intro T Q
  change Fiber G Z T at Q
  let := TwistBaseChange.action T.hom G Z
  have : IsAffineHom ((baseChange T.hom).obj G).X.hom :=
    MorphismProperty.pullback_snd (P := @IsAffineHom) G.X.hom T.hom inferInstance
  exact ⟨Q.P.X, ⟨chartFiberIso G Z Q⟩, Q.P.property_of_group (@Smooth)
    (MorphismProperty.pullback_snd (P := @Smooth) G.X.hom T.hom inferInstance), Q.P.surjective⟩

variable [IsSeparated Z.hom]

theorem slice_etale (he : Etale (sliceOrbit G Z i).left) (hs : Surjective (sliceOrbit G Z i).left) :
    IsPresentation (quotient G Z) @Etale (restrictObj i (chart G Z)) := by
  let : ∀ T : Over S, IsGroupoid ((quotient G Z).obj (.mk (op T))) := fun _ => inferInstance
  exact Langlands.Ngo.Hitchin.RigidifiedRepresentation.etale_of_presentation
    (quotientAffineDiagonalStatement G Z).hasSchemeDiagonal
    (chart_smoothSurjective G Z) _ _ (sliceFiberIso G Z i) he hs

/-- A transverse family meeting every orbit gives a Deligne–Mumford quotient. -/
theorem deligneMumford_of_slice (he : Etale (sliceOrbit G Z i).left)
    (hs : Surjective (sliceOrbit G Z i).left) : IsDeligneMumford (quotient G Z) :=
  ⟨groupoidStack G Z quotientStackStatement,
    (quotientAffineDiagonalStatement G Z).hasSchemeDiagonal.hasSpaceDiagonal,
    U, restrictObj i (chart G Z), slice_etale G Z i he hs⟩

end Langlands.GroupScheme.FppfTorsor.QuotientObject
