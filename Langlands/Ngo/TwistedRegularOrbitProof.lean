import Langlands.Ngo.TwistedRegularOrbit
import Langlands.Ngo.FramedPullback
import Langlands.Ngo.CentralizerFrames
import Langlands.Ngo.RegularOrbitProof

/-! # Descent of the regular section orbit -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
open CategoryTheory AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.GroupScheme.Lie
open Langlands.GroupScheme.ActionStabilizer
open scoped CategoryTheory.MonObj
universe u v w z

open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme.SchemeAction

namespace Langlands.Ngo

section

variable {S : Scheme.{u}} {G : GroupScheme S} {C Z : Over S} {b : SchemeAction G Z}
  {ε : C ⟶ Z} {W : Z.left.Opens}

theorem SmoothSectionOrbit.range_eq (h : SmoothSectionOrbit b ε W) :
    Set.range (sectionOrbit b ε).left = (W : Set _) := by
  obtain ⟨hr, _, hs⟩ := h
  refine Set.Subset.antisymm hr ?_
  intro y hy
  obtain ⟨x, hx⟩ := (liftToOpen W (sectionOrbit b ε) hr).left.surjective ⟨y, hy⟩
  refine ⟨x, ?_⟩
  have e := congrArg Over.Hom.left (liftToOpen_comp W (sectionOrbit b ε) hr)
  rw [← e, Over.comp_left, Scheme.Hom.comp_apply, hx]
  rfl

private theorem smoothSectionOrbit_of_range (hs : Smooth (sectionOrbit b ε).left)
    (he : Set.range (sectionOrbit b ε).left = (W : Set _)) : SmoothSectionOrbit b ε W := by
  let t := liftToOpen W (sectionOrbit b ε) he.le
  let i := openSubschemeι W
  have : IsOpenImmersion i.left := inferInstanceAs (IsOpenImmersion W.ι)
  have ht : t.left ≫ i.left = (sectionOrbit b ε).left :=
    congrArg Over.Hom.left (liftToOpen_comp _ _ _)
  refine ⟨he.le, ?_, ?_⟩
  · exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Smooth)
      (IsPullback.of_horiz_isIso_mono
        (show CommSq (𝟙 _) t.left (sectionOrbit b ε).left i.left from ⟨by simp [ht]⟩)) hs
  · constructor
    intro y
    obtain ⟨x, hx⟩ := he.ge (show i.left y ∈ W from y.property)
    refine ⟨x, i.left.isOpenEmbedding.injective ?_⟩
    change (t.left ≫ i.left) x = _
    rwa [ht]

end

namespace ToralTwist.KostantPair

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {p : SplitPinning G}
  {X : Type u} [AddCommGroup X] {I : Type w} [Finite I] {Y : Type z} [AddCommGroup Y]
  {P : RootDatum I X Y} {e : RootPairing.Equiv p.rootDatum P}
  {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)} {D : Type v} [Group D]
  {ρ : EtaleRightTorsor S D} {a : D →* P.Aut} {A : ToralTwist f ρ a}
  {β : D →* p.basedRootDatumAut}
  {B : TwistedGroup ρ (((GroupScheme.baseChange f).mapAut G).comp
    (p.basedRootDatumAutLift.comp β))}
  {V : RelativeVector G} {W : RelativeVector ((GroupScheme.baseChange f).obj G)}
  {U : RelativeVector B.bundle} {T : Over S}
  {χ : vectorScheme G ⟶ toralBase k p.rootDatum}
  {ε : toralBase k p.rootDatum ⟶ vectorScheme G}
  (K : KostantPair p e A B V W U χ ε)

private theorem base_natural {R : Over S} (i : R ⟶ T) (s : ρ.F.obj (op T))
    (c : (Over.map f).obj T ⟶ toralBase k p.rootDatum) :
    A.splitBaseFrame p e (ρ.F.map i.op s) ((Over.map f).map i ≫ c) =
      i ≫ A.splitBaseFrame p e s c := by
  change A.base.chart _ ((Over.mapPullbackAdj f).homEquiv R _
      (𝟙 _ ≫ ((Over.map f).map i ≫ c) ≫ (toralBaseIso k e).inv)) =
    i ≫ A.base.chart s ((Over.mapPullbackAdj f).homEquiv T _
      (𝟙 _ ≫ c ≫ (toralBaseIso k e).inv))
  rw [Category.id_comp, Category.id_comp, Category.assoc,
    Adjunction.homEquiv_naturality_left, A.base.naturality]

/-- The family orbit is identified in a frame by taking the product of the
frames of the acting group and the parameter. -/
def orbitFrame : FramedMap ρ f (sectionOrbit (adjointAction G) ε)
    (sectionOrbit U.adjointAction K.pair.sectionMap) where
  source s := liftEquiv.symm.trans <|
    (Equiv.prodCongr (B.splitGroupFrame s).toEquiv (A.splitBaseFrame p e s)).trans liftEquiv
  target s := B.splitLieFrame V W U s
  source_natural i s y := by
    change lift (B.splitGroupFrame _ (((Over.map f).map i ≫ y) ≫ fst _ _))
        (A.splitBaseFrame p e _ (((Over.map f).map i ≫ y) ≫ snd _ _)) =
      i ≫ lift (B.splitGroupFrame s (y ≫ fst _ _)) (A.splitBaseFrame p e s (y ≫ snd _ _))
    rw [Category.assoc, Category.assoc, B.splitGroupFrame_natural, base_natural,
      ← comp_lift]
  target_natural i s x := B.splitLieFrame_natural V W U i s x
  square s y := by
    change B.splitLieFrame V W U s (y ≫ sectionOrbit _ _) =
      lift (B.splitGroupFrame s (y ≫ fst _ _)) (A.splitBaseFrame p e s (y ≫ snd _ _)) ≫
        sectionOrbit _ _
    rw [sectionOrbit, sectionOrbit, SchemeAction.naturality, SchemeAction.naturality,
      lift_fst, lift_snd_assoc, B.splitLieFrame_adjoint, K.section_frame, Category.assoc]

end ToralTwist.KostantPair

theorem twistedRegularOrbit : TwistedRegularOrbitStatement.{u,v,w,z} := by
  intro k _ G _ p hc X _ I _ Y _ P e S f D _ ρ a A β B V W U χ ε K
  have hr := (regularOrbit k G p hc (adjointAction G) (vectorActions G).adjoint_spec
    χ K.isCharacteristic ε K.isKostant).2
  have hs := K.orbitFrame.smooth hr.smooth
  have he : Set.range (sectionOrbit U.adjointAction K.pair.sectionMap).left =
      (K.regular : Set _) := (sectionOrbit U.adjointAction K.pair.sectionMap).left.isOpenMap.isOpen_range.interior_eq.symm
  refine ⟨he, smoothSectionOrbit_of_range hs he, ?_⟩
  intro T s x
  apply TopologicalSpace.Opens.ext
  change (B.splitLieFrame V W U s x).left ⁻¹' (K.regular : Set _) =
    x.left ⁻¹' (lieRegular p (adjointAction G) : Set _)
  rw [← he, ← hr.range_eq]
  exact K.orbitFrame.range s x

end Langlands.Ngo
