import Langlands.Ngo.Hitchin.DiscSectionModel
import Langlands.Ngo.Hitchin.GeometricPuncture

/-! # Products of loop factors at the marked discs -/

noncomputable section
universe u v w z
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor Langlands.GroupScheme.Loop
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin.DiscProduct
open TwistBaseChange DiscLoop FamilyDisc
open scoped HiggsPair

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

attribute [local instance] TwistBaseChange.action

/-- Products of classifications by discrete points, with their componentwise
object map. -/
def discreteProduct {I : Type u} {D : I → Type v} [∀ i, Category.{w} (D i)]
    {T : I → Type z} (e : ∀ i, D i ≌ Discrete (T i)) : (∀ i, D i) ≌ Discrete (∀ i, T i) := by
  refine (Equivalence.pi e).trans (discreteClasses (fun x i => (x i).as) ?_ ?_ ?_)
  · exact fun y => ⟨fun i => Discrete.mk (y i), rfl⟩
  · intro x y
    constructor
    · intro h
      exact ⟨fun i => eqToHom (congrArg Discrete.mk (congrFun h i))⟩
    · rintro ⟨f⟩
      exact funext fun i => Discrete.eq_of_hom (f i)
  · exact fun x y => ⟨fun f g => funext fun i => Subsingleton.elim (f i) (g i)⟩

section Pairs
variable {k : Type u} [Field k] [PerfectField k] (X : Over (Spec (CommRingCat.of k)))
  [SmoothOfRelativeDimension 1 X.hom] [IsSeparated X.hom]
  (R : CommAlgCat.{u} k) (s : Finset X.left) (δ : ∀ x : s, Coordinate X x)
  (hs : ∀ x : s, IsClosed ({x.val} : Set X.left))
  {G : GroupScheme (curve X R)} [IsAffineHom G.X.hom] [Flat G.X.hom]
  [LocallyOfFinitePresentation G.X.hom] {Z : Over (curve X R)} [ModObj G.X Z] [IsAffineHom Z.hom]
  {T : Type (u+1)} [Category.{u} T] (e : T ≌ QuotientObject G Z) (P : T)

local notation "u₁" => away X R s hs
local notation "i₁" => punctureOpen X R s δ hs
local notation "j₂" => punctureIn X R s δ
local notation "p₁" => indexedPairGluing X R s δ hs G Z cartierDiagramStatement
local notation "r₁" => Functor.comp (Equivalence.functor e)
  (QuotientObject.pullbackFunctor G Z (Over.hom u₁))

private def pairProduct {Y : s → Type (u+1)}
    (b : ∀ x, StructuredArrow ((QuotientObject.reindex G Z (i₁ x)).obj ((r₁).obj P))
      (QuotientObject.reindex G Z (j₂ x)) ≌ Discrete (Y x)) :
    factors (e.trans p₁) P ≌ Discrete (∀ x, Y x) := by
  unfold factors
  dsimp +instances only [QuotientObject.pseudofunctor, LocallyDiscrete.mkPseudofunctor,
    pseudofunctorOfIsLocallyDiscrete, Quiver.Hom.toLoc, Functor.toCatHom,
    Cat.str, Cat.of, Bundled.of, Opposite.unop_op, Quiver.Hom.unop_op]
  exact discreteProduct b

end Pairs

section General
variable {k : Type u} [Field k] [PerfectField k] (X : Over (Spec (CommRingCat.of k)))
  [SmoothOfRelativeDimension 1 X.hom] [IsSeparated X.hom]
  (R : CommAlgCat.{u} k) (s : Finset X.left) (δ : ∀ x : s, Coordinate X x)
  (hs : ∀ x : s, IsClosed ({x.val} : Set X.left)) {C : Over X.left}
  (a : Parameter X C (test R)) {G : GroupScheme X.left} {V : Over X.left} [b : ModObj G.X V]
  (χ : V ⟶ C) (h : HiggsPair.Invariant G χ) (P : HiggsFiber X a χ h)
  {J : CommGroupScheme C.left} (E : StabilizerEvaluation (G := G) b χ J.toGrp)

local notation "K₀" => fun x : s => CommRingCat.of (atPoint X x R)
local notation "d₀" => fun x : s => FamilyDisc.discMap X x R (δ x)
local notation "i₀" => punctureOpen X R s δ hs

/-- One integral frame of the reference bundle at each mark. -/
abbrev ReferenceSections := ∀ x : s, 𝟙_ _ ⟶ (P.pair.bundle.pullback (d₀ x)).X

variable (q : ReferenceSections X R s δ a χ h P) (O : V.left.Opens)

/-- The local centralizer Grassmannians. Each is evaluated on the coefficient
ring of the corresponding disc. -/
abbrev LoopPicard (J : CommGroupScheme C.left) :=
  ∀ x : s, Grassmannian (k := K₀ x) ((baseChange (d₀ x)).obj (centralizer X J a).toGrp)
    (selfTest (K₀ x))

/-- Points of the product of the twisted local Springer fibres. -/
abbrev LoopSpringer := ∀ x : s,
  (fixedDatum (k := K₀ x) (referenceField (k := K₀ x) P (d := d₀ x) (q x)) O).fibre.toFunctor.obj
    (selfTest (K₀ x))

variable [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
  [IsAffineHom χ.left] [IsAffineHom J.X.hom] [Flat J.X.hom] [LocallyOfFinitePresentation J.X.hom]

local notation "I₀" => unit X R a J
local notation "v₀" => unitSection (J := J) X R s hs a
local notation "A₀" => fun x : s => selfTest (K₀ x)
local notation "G₀" => familyGroup X G (test R)

local instance : IsAffineHom (G₀).X.hom :=
  MorphismProperty.pullback_snd (P := @IsAffineHom) G.X.hom (family X (test R)).hom inferInstance
local instance : Flat (G₀).X.hom :=
  inferInstanceAs (Flat (pullback.snd G.X.hom (family X (test R)).hom))
local instance : LocallyOfFinitePresentation (G₀).X.hom :=
  inferInstanceAs (LocallyOfFinitePresentation (pullback.snd G.X.hom (family X (test R)).hom))

/-- Centralizer modifications at all marks as tuples of Grassmannian points. -/
def loopPicardEquivalence : PicardFactors X R s δ hs a J ≌ Discrete (LoopPicard X R s δ a J) := by
  exact discreteProduct (fun x : s => sectionPicard (k := K₀ x) (A := A₀ x) E P
    (selfTest_comp (k := K₀ x) (d₀ x)) (q x) O (i₀ x) (I := I₀) v₀)

/-- Higgs modifications at all marks as tuples of Springer points. -/
def loopSpringerEquivalence : PairFactors X R s δ hs a χ h P ≌
    Discrete (LoopSpringer X R s δ a χ h P q O) := by
  let e := fun x : s => sectionSpringer (k := K₀ x) (A := A₀ x) E P
    (selfTest_comp (k := K₀ x) (d₀ x)) (q x) O (i₀ x)
  exact pairProduct X R s δ hs (HiggsFiber.fixedFieldEquivalence a χ h) P e

/-- The componentwise action on points of the two loop factors. -/
def loopSmul (z : LoopPicard X R s δ a J) (y : LoopSpringer X R s δ a χ h P q O) :
    LoopSpringer X R s δ a χ h P q O := fun x =>
  (sectionAction (k := K₀ x) (A := A₀ x) (d := d₀ x) E P (q x) O).smul (z x) (y x)

variable {rs : C.left.Opens} (he : E.IsGerbePresentation O)
  (hu : χ.left ⁻¹ᵁ rs ≤ O) (hi : Set.range ((FamilyDisc.away X R s hs).hom ≫ a.left) ⊆ rs)
  (L : PicardFactors X R s δ hs a J) (M : PairFactors X R s δ hs a χ h P)

local notation "F₀" => gerbeFrames X R s δ hs a χ h P E he hu hi
local notation "l₀" => loopPicardEquivalence X R s δ hs a χ h P E q O
local notation "m₀" => loopSpringerEquivalence X R s δ hs a χ h P E q O

omit [IsAffineHom J.X.hom] [Flat J.X.hom] [LocallyOfFinitePresentation J.X.hom] in
theorem loopSpringerEquivalence_apply (x : s) :
    ((m₀).functor.obj M).as x =
      ((sectionSpringer (k := K₀ x) (A := A₀ x) E P
        (selfTest_comp (k := K₀ x) (d₀ x)) (q x) O (i₀ x)).functor.obj
          (pairAt X R s δ hs a χ h P M x)).as := by
  dsimp +instances only [loopSpringerEquivalence, pairProduct, pairAt, discreteProduct,
    Equivalence.trans, Equivalence.pi, Functor.pi, Functor.comp_obj, discreteClasses,
    Functor.asEquivalence]
  rfl

omit [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] [IsAffineHom χ.left] in
theorem loopPicardEquivalence_apply (x : s) :
    ((l₀).functor.obj L).as x =
      ((sectionPicard (k := K₀ x) (A := A₀ x) E P
        (selfTest_comp (k := K₀ x) (d₀ x)) (q x) O (i₀ x) (I := I₀) v₀).functor.obj
          (torsorAt X R s δ hs a L x)).as := rfl

/-- The gluing operation furnished by the gerbe is the product of the Springer
Picard actions under the two equivalences. -/
theorem gerbe_loopSmul :
    loopSmul X R s δ a χ h P E q O ((l₀).functor.obj L).as ((m₀).functor.obj M).as =
      ((m₀).functor.obj ((localAction X R s δ hs a χ h P E F₀).obj (L, M))).as := by
  funext x
  have h₀ := section_smul (k := K₀ x) (A := A₀ x) (selfTest_comp (k := K₀ x) (d₀ x)) (q x) O v₀
    (gerbeActionAt X R s δ hs a χ h P E he hu hi L M x)
    (gerbeActionAt_apply X R s δ hs a χ h P E he hu hi L M x)
  have hl := loopPicardEquivalence_apply X R s δ hs a χ h P E q O L x
  have hm := loopSpringerEquivalence_apply X R s δ hs a χ h P E q O M x
  have hn := loopSpringerEquivalence_apply X R s δ hs a χ h P E q O
    ((localAction X R s δ hs a χ h P E F₀).obj (L, M)) x
  exact (congrArg₂ (sectionAction (k := K₀ x) (A := A₀ x) (d := d₀ x) E P (q x) O).smul
    hl hm).trans (h₀.trans hn.symm)

end General

section Geometric
variable {k : Type u} [Field k] [IsAlgClosed k] (X : Over (Spec (CommRingCat.of k)))
  [SmoothOfRelativeDimension 1 X.hom] [IsSeparated X.hom]
  (Ω : Type u) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
  (s : Finset X.left) (δ : ∀ x : s, Coordinate X x)
  (hs : ∀ x : s, IsClosed ({x.val} : Set X.left)) {C : Over X.left}
  (a : Parameter X C (test (CommAlgCat.of k Ω))) {G : GroupScheme X.left} {V : Over X.left}
  [b : ModObj G.X V] (χ : V ⟶ C) (h : HiggsPair.Invariant G χ) (P : HiggsFiber X a χ h)
  [IsAffineHom G.X.hom] [Smooth G.X.hom]

local notation "R₀" => CommAlgCat.of k Ω

/-- At geometric parameters for a smooth affine group, choose the integral
frames needed in the two product equivalences. -/
def geometricReferenceSections : ReferenceSections X R₀ s δ a χ h P := by
  intro x
  let F := atPoint X x R₀
  let e : F ≃+* Ω := atPointEquiv X Ω x (hs x)
  let _ : Field F := (MulEquiv.isField (Field.toIsField Ω) e.toMulEquiv).toField
  have : IsAlgClosed F := IsAlgClosed.of_ringEquiv Ω _ e.symm
  let d := FamilyDisc.discMap X x R₀ (δ x)
  let H := (baseChange d).obj (familyGroup X G (test R₀))
  have : Smooth H.X.hom :=
    inferInstanceAs (Smooth (pullback.snd (pullback.snd G.X.hom (family X (test R₀)).hom) d))
  have : IsAffineHom H.X.hom := MorphismProperty.pullback_snd (P := @IsAffineHom) _ d
    (MorphismProperty.pullback_snd (P := @IsAffineHom) G.X.hom (family X (test R₀)).hom inferInstance)
  exact (smoothDiscSection F (H := H) (P.pair.bundle.pullback d)).some

end Geometric
end Langlands.Ngo.Hitchin.DiscProduct
