import Langlands.Ngo.Hitchin.DiscAction
import Langlands.Ngo.Hitchin.GerbeDiscOrbit

/-! # The groupoid given by local diagonal arrows -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.Ngo.Hitchin.DiscProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 170000
set_option maxHeartbeats 1550000

section

variable {S T : Type (u+1)} [Category.{u} S] [Category.{u} T]

/-- A presentation of the arrows between images of a functor. -/
structure ArrowPresentation (p : S ⥤ T) where
  Arrow : S → S → Type (u+1)
  realize : ∀ x y, Arrow x y ≃ (p.obj x ⟶ p.obj y)

namespace ArrowPresentation

variable {p : S ⥤ T} (b : ArrowPresentation p)

/-- The original objects equipped with the presented arrows. -/
structure Object (b : ArrowPresentation p) where
  factors : S

instance : Category.{u+1} b.Object where
  Hom x y := b.Arrow x.factors y.factors
  id x := (b.realize _ _).symm (𝟙 (p.obj x.factors))
  comp {x y z} f g := (b.realize x.factors z.factors).symm
    (b.realize x.factors y.factors f ≫ b.realize y.factors z.factors g)
  id_comp := by intros; simp
  comp_id := by intros; simp
  assoc := by intros; simp

/-- Realization determines composition uniquely. -/
def comparison : b.Object ⥤ T where
  obj x := p.obj x.factors
  map {x y} f := b.realize x.factors y.factors f
  map_id _ := (b.realize _ _).apply_symm_apply _
  map_comp _ _ := (b.realize _ _).apply_symm_apply _

instance : b.comparison.Full where
  map_surjective {x y} := (b.realize x.factors y.factors).surjective

instance : b.comparison.Faithful where
  map_injective {x y} := (b.realize x.factors y.factors).injective

instance [IsGroupoid T] : IsGroupoid b.Object := isGroupoid_of_reflects_iso b.comparison

/-- The functor from the given category to its presentation. -/
def project : S ⥤ b.Object where
  obj x := ⟨x⟩
  map {x y} f := (b.realize x y).symm (p.map f)
  map_id x := congrArg (b.realize x x).symm (p.map_id x)
  map_comp {x y z} f g := by
    apply b.comparison.map_injective
    rw [b.comparison.map_comp]
    change b.realize x z ((b.realize x z).symm (p.map (f ≫ g))) =
      b.realize x y ((b.realize x y).symm (p.map f)) ≫ b.realize y z ((b.realize y z).symm (p.map g))
    simp

/-- The comparison factors the original functor. -/
def factorization : b.project ⋙ b.comparison ≅ p := by
  refine NatIso.ofComponents (fun _ => Iso.refl _) ?_
  intro x y f
  rw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id]
  exact (b.realize x y).apply_symm_apply _

instance [p.EssSurj] : b.comparison.EssSurj where
  mem_essImage x := ⟨⟨p.objPreimage x⟩, ⟨p.objObjPreimageIso x⟩⟩

instance [p.EssSurj] : b.comparison.IsEquivalence where

end ArrowPresentation
end

open CategoryTheory.MonoidalCategory
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open scoped CategoryTheory.MonObj CategoryTheory.Obj

open FamilyDisc

variable {k : Type u} [Field k] [PerfectField k] (X : Over (Spec (CommRingCat.of k)))
  [SmoothOfRelativeDimension 1 X.hom] [IsSeparated X.hom]
  (R : CommAlgCat.{u} k) (s : Finset X.left) (δ : ∀ x : s, Coordinate X x)
  (hs : ∀ x : s, IsClosed ({x.val} : Set X.left)) {C : Over X.left}
  (a : Parameter X C (test R)) {G : GroupScheme X.left} {V : Over X.left} [b : ModObj G.X V]
  (χ : V ⟶ C) (h : HiggsPair.Invariant G χ) [IsAffineHom G.X.hom] [Flat G.X.hom]
  [LocallyOfFinitePresentation G.X.hom] [IsAffineHom χ.left]
  (P : HiggsFiber X a χ h) {J : CommGroupScheme C.left}
  [IsAffineHom J.X.hom] [Flat J.X.hom] [LocallyOfFinitePresentation J.X.hom]
  (E : StabilizerEvaluation (G := G) b χ J.toGrp)

attribute [local instance] TwistBaseChange.action

local notation "j₀" => restrictTorsor X R s δ hs a J
local notation "p₀" => productMap X R s δ hs a χ h P E
local notation "i₀" => Over.hom (away X R s hs)
local notation "J₁" => Functor.obj (baseChange i₀) (CommGroupScheme.toGrp (centralizer X J a))
local notation "r₁" => HiggsFiber.restrictFixed i₀ a h
local notation "j₁" => FppfTorsor.pullbackFunctor (CommGroupScheme.toGrp (centralizer X J a)) i₀

local instance : IsAffineHom (J₁).X.hom :=
  MorphismProperty.pullback_snd (P := @IsAffineHom) _ i₀
    (MorphismProperty.pullback_snd (P := @IsAffineHom) J.X.hom a.left inferInstance)
local instance : Flat (J₁).X.hom :=
  inferInstanceAs (Flat (pullback.snd (pullback.snd J.X.hom a.left) i₀))
local instance : LocallyOfFinitePresentation (J₁).X.hom :=
  inferInstanceAs (LocallyOfFinitePresentation (pullback.snd (pullback.snd J.X.hom a.left) i₀))

local instance : IsGroupoid ((QuotientObject.pseudofunctor (familyGroup X G (test R))
    (HiggsFiber.fieldSpace a χ h)).obj (.mk (Opposite.op (away X R s hs)))) :=
  inferInstanceAs (IsGroupoid (QuotientObject.Fiber (familyGroup X G (test R))
    (HiggsFiber.fieldSpace a χ h) (away X R s hs)))

local notation "r₀" => restrictPair X R s δ hs a χ h
local notation "e₀" => higgsDiscGluing X R s δ hs a χ h
local notation "e₁" => torsors X R s δ hs a J
local notation "t₀" => picardAction E a h

/-- Frames of the actual disc product. -/
abbrev PairFrames := FramedAction j₀ r₀ ((j₀).obj (unit X R a J)) ((r₀).obj P) t₀

variable {U : V.left.Opens} {rs : C.left.Opens} (he : E.IsGerbePresentation U)
  (hu : χ.left ⁻¹ᵁ rs ≤ U) (hi : Set.range ((away X R s hs).hom ≫ a.left) ⊆ rs)

set_option maxHeartbeats 2300000 in
/-- The regular gerbe and regular semisimplicity on the complement supply
all frame bijections for the Picard action. -/
def gerbeFrames : PairFrames X R s δ hs a χ h P E := by
  have reg : P.RegularOver E i₀ := P.regularOver_of_band he.band hu hi
  have rel : ∀ Q, LocallyRelated ((r₁).obj P) Q :=
    FieldConjugacy.locallyRelated (HiggsFiber.fieldConjugacy_of_gerbe h he hu hi) _
  let v : 𝟙_ (Over (away X R s hs).left) ⟶ ((j₁).obj (unit X R a J)).X :=
    (1 : 𝟙_ (Over (away X R s hs).left) ⟶ (J₁).X)
  have d := P.restrictedFrames E i₀ reg rel (I := unit X R a J) v
  unfold PairFrames
  dsimp +instances only [QuotientObject.pseudofunctor, FppfTorsor.pseudofunctor,
    LocallyDiscrete.mkPseudofunctor, pseudofunctorOfIsLocallyDiscrete, Cat.str, Cat.of,
    Bundled.of, Opposite.unop_op]
  exact d

variable (F : PairFrames X R s δ hs a χ h P E)

private def alongGlue {ι₀ : Type u} {U T : Type (u+1)} [Category.{u} U] [Category.{u} T]
    [IsGroupoid U] {V W : ι₀ → Type (u+1)} [∀ i, Category.{u} (V i)] [∀ i, Category.{u} (W i)]
    {L : ∀ i, U ⥤ W i} {D : ∀ i, V i ⥤ W i} (e : T ≌ DiscFrames.Patches L D) (P : T) :
    factors e P ≌ StructuredArrow ((onOpen e).obj P) (onOpen e) :=
  (DiscFrames.framedGlue e ((onOpen e).obj P)).asEquivalence

/-- The framed gluing equivalence with underlying functor `gluePairs`. -/
def pairFramesEquivalence : PairFactors X R s δ hs a χ h P ≌
    StructuredArrow ((r₀).obj P) r₀ :=
  alongGlue e₀ P

local notation "d₀" => pairFramesEquivalence X R s δ hs a χ h P

/-- Translate a tuple of pair modifications by a tuple of Picard modifications. -/
def localAction : PicardFactors X R s δ hs a J × PairFactors X R s δ hs a χ h P ⥤
    PairFactors X R s δ hs a χ h P := FramedAction.act e₁ d₀ F

variable (M N : PairFactors X R s δ hs a χ h P) (B B' : Picard X J a)

set_option maxHeartbeats 2600000 in
/-- Local diagonal arrows with a prescribed presentation of the global difference. -/
def LocalArrows (D : ContractedProduct B'.inverse B) :=
  Quotient (FramedAction.Representative.changes e₁ d₀ F M N D.Q)

set_option maxHeartbeats 3800000 in
/-- Realization of local diagonal arrows by twisting and gluing. -/
def localArrowsEquiv (D : ContractedProduct B'.inverse B) :
    LocalArrows X R s δ hs a χ h P E F M N B B' D ≃ ((p₀).obj (M, B) ⟶ (p₀).obj (N, B')) := by
  have e := FramedAction.Representative.quotientEquiv e₁ d₀ F M N D.Q
  have g := HiggsFiber.twistHomEquiv E D ((glue e₀ P).obj M) ((glue e₀ P).obj N)
  exact e.trans g.symm

/-- Presentation of the product by local arrows modulo simultaneous changes
of the translating tuple. Composition is transported by `localArrowsEquiv`. -/
def diagonal : ArrowPresentation p₀ where
  Arrow x y := LocalArrows X R s δ hs a χ h P E F x.1 y.1 x.2 y.2
    (HiggsFiber.productTorsor y.2.inverse x.2)
  realize x y := localArrowsEquiv X R s δ hs a χ h P E F x.1 y.1 x.2 y.2
    (HiggsFiber.productTorsor y.2.inverse x.2)

/-- Equivalence of the presented groupoid with the fibre under the puncture
section hypothesis. -/
def discEquivalence (ht : PunctureSections X R s δ a J) :
    (diagonal X R s δ hs a χ h P E (gerbeFrames X R s δ hs a χ h P E he hu hi)).Object ≌
      HiggsFiber X a χ h := by
  have := productMap_essSurj_of_punctures X R s δ hs a χ h P E he hu hi ht
  exact (diagonal X R s δ hs a χ h P E (gerbeFrames X R s δ hs a χ h P E he hu hi)).comparison.asEquivalence

end Langlands.Ngo.Hitchin.DiscProduct
