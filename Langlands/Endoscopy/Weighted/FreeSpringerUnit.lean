import Langlands.GroupScheme.Loop.SpringerRegularOrbit
import Langlands.GroupScheme.OrbitFrameTorsorProof
import Langlands.Ngo.Hitchin.DiscLoopFactors

/-! # A free local Picard orbit through the unit modification -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor Langlands.GroupScheme.Loop
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open CategoryTheory.Limits

namespace Langlands.GroupScheme.Loop.SpringerDatum
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

variable {k : CommRingCat.{u}} {J G : GroupScheme (Spec (CommRingCat.of (PowerSeries k)))}
    (D : SpringerDatum G) [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (A : CommAlgCat.{u} k)

/-- The identity modification with its tautological Springer section,
without a condition on the regular locus of the datum. -/
def unitModification : D.fibre.toFunctor.obj A :=
  ⟨Picard.unit G A, (D.mem_fibre_iff (ofLoop G 1)).mpr ⟨D.unitSection A⟩⟩

variable [IsAffineHom G.X.hom] [IsAffineHom J.X.hom] [Smooth J.X.hom]
    [IsCommMonObj J.X] [IsSeparated D.V.hom] {θ : J ⟶ G}

/-- When the reference section has the full stabilizer as its Picard
group scheme, the action at the identity modification is free. -/
theorem unitModification_free (hf : D.Fixes θ) (he : D.Extends θ)
    (hθ : IsOrbitStabilizer θ D.gamma) :
    Function.Injective (fun z => (D.picardAction twistedTorsorStatement hf he A).smul z
      (D.unitModification A)) := by
  let st := stable hf he Set.univ A
  suffices h : ∀ y : D.fibre.toFunctor.obj A, ∀ p q : Grassmannian J A,
      Picard.act twistedTorsorStatement st p (D.unitModification A) = y →
      Picard.act twistedTorsorStatement st q (D.unitModification A) = y → p = q from
    fun p q e => h _ p q e rfl
  rintro ⟨_, x, s, rfl, _⟩ p q
  induction p using Quotient.inductionOn with
  | _ p =>
    induction q using Quotient.inductionOn with
    | _ q =>
      intro hp hq
      have ext (r : Framed J A) := Picard.act_unit_iff twistedTorsorStatement st r
        (D.unitModification A) rfl x
      have hp' := (ext p).mp (congrArg Subtype.val hp)
      have hq' := (ext q).mp (congrArg Subtype.val hq)
      have hl : s.HasLocalReferenceFrame := by
        obtain ⟨i, hi⟩ := hp'
        exact ⟨p.P.X, p.P.flat, p.P.lfp, p.P.surjective, i.hom,
          s.isReferenceFrame_of_along hθ i hi⟩
      obtain ⟨b, -, hu⟩ := s.unique_reduction orbitFrameTorsor hθ hl
      exact (Quotient.sound (hu p hp')).trans (Quotient.sound (hu q hq')).symm

end Langlands.GroupScheme.Loop.SpringerDatum

namespace Langlands.Ngo.Hitchin.DiscLoop
open TwistBaseChange HiggsFiber
open scoped HiggsPair
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
attribute [local instance] TwistBaseChange.action

variable {k : CommRingCat.{u}} {B : Scheme.{u}} {X S : Over B} {V C : Over X.left}
  {G : GroupScheme X.left} [b : ModObj G.X V] {J : CommGroupScheme C.left}
  {χ : V ⟶ C} {h : HiggsPair.Invariant G χ} {a : Parameter X C S}
  {E : StabilizerEvaluation (G := G) b χ J.toGrp}
  {d : Spec (CommRingCat.of (PowerSeries k)) ⟶ (family X S).left}
  {O : V.left.Opens} (he : E.IsRegularOn O)

local notation "J₀" => CommGroupScheme.toGrp (centralizer X J a)
local notation "G₀" => familyGroup X G S
local notation "J₁" => Functor.obj (baseChange d) J₀
local notation "G₁" => Functor.obj (baseChange d) G₀

include he in
/-- The full stabilizer property on a regular disc field follows by
reading all test points in the original family. -/
theorem fixedCentralizer_stabilizer (r : 𝟙_ _ ⟶ (Over.pullback d).obj (fieldSpace a χ h))
    (hr : Set.range (originalField h r).left ⊆ O) :
    IsOrbitStabilizer (fixedCentralizer E r O).hom r := by
  have reg (W : Over (Spec (CommRingCat.of (PowerSeries k)))) :
      Set.range (originalField h (toUnit W ≫ r)).left ⊆ O := by
    rw [originalField_comp, Over.comp_left]
    rintro _ ⟨w,rfl⟩
    exact hr ⟨(toUnit W).left w,rfl⟩
  constructor
  · constructor
    intro W i j hij
    rw [fixedCentralizer_hom, fixedCentralizer_hom] at hij
    have e := congrArg (originalGroup G W d) hij
    rw [fieldEvaluation_spec, fieldEvaluation_spec] at e
    exact (baseChangePointsEquiv d J₀ W).injective
      ((baseChangePointsEquiv a.left J.toGrp _).injective ((he.injective (reg W) _ _ ) e))
  · intro W g
    constructor
    · intro hg
      have hf := congrArg (originalField h) hg
      rw [originalField_smul] at hf
      obtain ⟨i, hi, -⟩ := he _ (reg W) _ (originalField_char (toUnit W ≫ r)).symm
        (originalGroup G W d g) hf
      let l := baseChangePointsEquiv a.left J.toGrp ((Over.map d).obj W)
      let t := baseChangePointsEquiv d J₀ W
      refine ⟨t.symm (l.symm i), ?_⟩
      rw [fixedCentralizer_hom]
      apply (originalGroup G W d).injective
      rw [fieldEvaluation_spec]
      exact (congrArg (E.eval _ _ (originalField_char (toUnit W ≫ r)).symm)
        ((congrArg l (t.apply_symm_apply _)).trans (l.apply_symm_apply _))).trans hi
    · rintro ⟨j,rfl⟩
      rw [fixedCentralizer_hom]
      exact fieldEvaluation_fixes E _ j

variable [IsAffineHom J.X.hom] [Smooth J.X.hom] [IsAffineHom G.X.hom]
  [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] [IsAffineHom χ.left]
  (P : HiggsFiber X a χ h) (q : 𝟙_ _ ⟶ (P.pair.bundle.pullback d).X)

local notation "r₀" => referenceField P (d := d) q
local notation "D₀" => fixedDatum r₀ O
local instance : Smooth (J₁).X.hom :=
  inferInstanceAs (Smooth (pullback.snd (pullback.snd J.X.hom a.left) d))
local instance : IsAffineHom (J₁).X.hom :=
  MorphismProperty.pullback_snd (P := @IsAffineHom) _ d
    (MorphismProperty.pullback_snd (P := @IsAffineHom) J.X.hom a.left inferInstance)
local instance : IsCommMonObj (J₁).X :=
  inferInstanceAs (IsCommMonObj ((CommGroupScheme.baseChange d).obj (centralizer X J a)).X)
local instance : Flat (G₀).X.hom :=
  inferInstanceAs (Flat (pullback.snd G.X.hom (family X S).hom))
local instance : LocallyOfFinitePresentation (G₀).X.hom :=
  inferInstanceAs (LocallyOfFinitePresentation (pullback.snd G.X.hom (family X S).hom))
local instance : Flat (G₁).X.hom :=
  inferInstanceAs (Flat (pullback.snd (pullback.snd G.X.hom (family X S).hom) d))
local instance : LocallyOfFinitePresentation (G₁).X.hom :=
  inferInstanceAs (LocallyOfFinitePresentation (pullback.snd (pullback.snd G.X.hom
    (family X S).hom) d))
local instance : IsAffineHom (G₁).X.hom :=
  MorphismProperty.pullback_snd (P := @IsAffineHom) _ d
    (MorphismProperty.pullback_snd (P := @IsAffineHom) G.X.hom (family X S).hom inferInstance)
local instance : IsSeparated (D₀).V.hom := by
  have : IsAffineHom (D₀).V.hom := MorphismProperty.pullback_snd (P := @IsAffineHom)
    (fieldSpace a χ h).hom d inferInstance
  infer_instance

include he in
theorem sectionAction_free (hr : Set.range (originalField h (referenceField P q)).left ⊆ O)
    (A : CommAlgCat.{u} k) :
    ∃ y, Function.Injective (fun z => (sectionAction (A := A) E P q O).smul z y) :=
  ⟨(D₀).unitModification A, (D₀).unitModification_free A (fixedCentralizer E r₀ O).hom_fixes
    (fixed_extends E r₀ O) (fixedCentralizer_stabilizer he r₀ hr)⟩

end Langlands.Ngo.Hitchin.DiscLoop

namespace Langlands.Ngo.Hitchin.DiscProduct
open DiscLoop FamilyDisc HiggsFiber
open scoped HiggsPair
attribute [local instance] TwistBaseChange.action
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))
  (R : CommAlgCat.{u} k) (s : Finset X.left) (δ : ∀ x : s, Coordinate X x)
  {C : Over X.left}
  (a : Parameter X C (test R)) {G : GroupScheme X.left} {V : Over X.left} [b : ModObj G.X V]
  (χ : V ⟶ C) (h : HiggsPair.Invariant G χ) (P : HiggsFiber X a χ h)
  {J : CommGroupScheme C.left} (E : StabilizerEvaluation (G := G) b χ J.toGrp)

local notation "K₀" => fun x : s => CommRingCat.of (atPoint X x R)
local notation "d₀" => fun x : s => FamilyDisc.discMap X x R (δ x)
variable (q : ReferenceSections X R s δ a χ h P) (O : V.left.Opens)
  [IsAffineHom J.X.hom] [Smooth J.X.hom] [IsAffineHom G.X.hom]
  [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] [IsAffineHom χ.left]

/-- Each disc reference field lands in the specified regular locus. -/
def DiscReferencesRegular : Prop :=
  ∀ x : s, Set.range (originalField h (referenceField (k := K₀ x) P (d := d₀ x) (q x))).left ⊆ O

/-- The product of the free unit orbits gives a free orbit of the
full translating group on the product of Springer fibres. -/
theorem exists_free_loop (he : E.IsRegularOn O) (hr : DiscReferencesRegular X R s δ a χ h P q O) :
    ∃ y, Function.Injective (fun z => loopSmul X R s δ a χ h P E q O z y) := by
  choose y hy using fun x : s => sectionAction_free (k := K₀ x) (d := d₀ x) he P (q x)
    (hr x) (selfTest (K₀ x))
  refine ⟨y, fun z w hz => ?_⟩
  funext x
  exact hy x (congrFun hz x)

end Langlands.Ngo.Hitchin.DiscProduct
