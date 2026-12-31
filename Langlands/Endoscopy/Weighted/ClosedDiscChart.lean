import Langlands.Endoscopy.Weighted.RegularDiscLabels
import Langlands.Endoscopy.Weighted.DiscPrincipalCoordinates
import Langlands.Endoscopy.Weighted.BranchSplitting

/-! # Geometric loop charts on the closed discs of a curve -/

noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor Langlands.GroupScheme.Loop
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
open Langlands.Endoscopy.Weighted

namespace Langlands.Ngo.Hitchin.DiscProduct
open FamilyDisc DiscLoop TwistBaseChange HiggsFiber
open scoped HiggsPair

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 250000
set_option maxRecDepth 8000
attribute [local instance] TwistBaseChange.action rationalLabelGroup

private def matchesLoop {k : CommRingCat.{u}} {K : Type u} [Field K] [Algebra k K]
    {G J : GroupScheme (Spec (CommRingCat.of (PowerSeries k)))} {D : SpringerDatum G}
    [Flat J.X.hom] [LocallyOfFinitePresentation J.X.hom]
    {C : Over (Spec (CommRingCat.of (PowerSeries k)))} {χ : D.V ⟶ C}
    {T : Type v} [Group T] {U : Subgroup T} {keep : T ⧸ U → Prop}
    (B : IntegralLoopChart K D U keep) (F : D.CentralizerFamily J χ) (t : T)
    (p : Grassmannian J (CommAlgCat.of k K)) : Prop :=
  ∃ j : (loop J).obj (CommAlgCat.of k K),
    B.toLoops t = F.referenceLoop (CommAlgCat.of k K) j ∧
    ofCoset J (CommAlgCat.of k K) (QuotientGroup.mk j) = p

variable {k : Type u} [Field k] [IsAlgClosed k] (X : Over (Spec (CommRingCat.of k)))
  [SmoothOfRelativeDimension 1 X.hom]
  (δ : ∀ x : X.left, Coordinate X x) {C : Over X.left}
  (a : Parameter X C (test (CommAlgCat.of k k))) {J : CommGroupScheme C.left}
  [IsAffineHom J.X.hom] [Flat J.X.hom] [LocallyOfFinitePresentation J.X.hom]
  {G : GroupScheme X.left} {V : Over X.left} [b : ModObj G.X V]
  (χ : V ⟶ C) (h : HiggsPair.Invariant G χ) (P : HiggsFiber X a χ h)
  (E : StabilizerEvaluation (G := G) b χ J.toGrp)
  [IsAffineHom G.X.hom] [Smooth G.X.hom] [IsAffineHom χ.left]
  (x : BranchSplitting.Closed X.left)

local notation "R₀" => CommAlgCat.of k k
local notation "F₀" => atPoint X x R₀
local notation "K₀" => CommRingCat.of F₀
local notation "d₀" => FamilyDisc.discMap X x R₀ (δ x)
local notation "A₀" => selfTest K₀
local notation "G₁" => Functor.obj (baseChange d₀) (familyGroup X G (test R₀))
local notation "J₁" => Functor.obj (baseChange d₀) (CommGroupScheme.toGrp (centralizer X J a))

/-- Use the coefficient ring itself as a field, retaining its ring structure. -/
@[instance_reducible] def closedDiscField : Field F₀ :=
  (MulEquiv.isField (Field.toIsField k) (atPointEquiv X k x x.property).toMulEquiv).toField

variable (q : 𝟙_ _ ⟶ (P.pair.bundle.pullback (FamilyDisc.discMap X x (CommAlgCat.of k k) (δ x))).X) (O : V.left.Opens)
  {T : Type v} [Group T]
local notation "r₀" => referenceField (k := K₀) P (d := d₀) q
local notation "D₀" => fixedDatum r₀ O
local notation "B₀" => fixedCentralizer E r₀ O

/-- The group, level and test comparison at a closed point. -/
abbrev ClosedDiscChart (U : Subgroup T) (keep : T ⧸ U → Prop) :=
  letI := closedDiscField X x
  IntegralLoopChart F₀ D₀ U keep

namespace ClosedDiscChart
variable {X δ a χ h P x q O} {U : Subgroup T} {keep : T ⧸ U → Prop}
  (B : ClosedDiscChart X δ a χ h P x q O U keep)

local instance : Field F₀ := closedDiscField X x
local instance : IsAlgClosed F₀ := IsAlgClosed.of_ringEquiv k _ (atPointEquiv X k x x.property).symm
local instance : Smooth (G₁).X.hom :=
  inferInstanceAs (Smooth (pullback.snd (pullback.snd G.X.hom (family X (test R₀)).hom) d₀))
local instance : IsAffineHom (G₁).X.hom :=
  MorphismProperty.pullback_snd (P := @IsAffineHom) _ d₀
    (MorphismProperty.pullback_snd (P := @IsAffineHom) G.X.hom (family X (test R₀)).hom inferInstance)
/-- A translation in the chart and a Picard class represented by the same loop. -/
def Represents (t : T) (p : localLabel X R₀ δ a J x) : Prop := by
  have : Flat (J₁).X.hom :=
    inferInstanceAs (Flat (pullback.snd (pullback.snd J.X.hom a.left) d₀))
  have : LocallyOfFinitePresentation (J₁).X.hom :=
    inferInstanceAs (LocallyOfFinitePresentation (pullback.snd (pullback.snd J.X.hom a.left) d₀))
  exact matchesLoop B (B₀) t p

/-- Coordinates at a marked disc. -/
def marked : {z // keep z} ≃ (D₀).fibre.toFunctor.obj A₀ := B.springerEquiv

theorem marked_translate (t : T) (p : localLabel X R₀ δ a J x) (ht : B.Represents E t p)
    (z w : {z // keep z}) (hw : w.val = t • z.val) :
    B.marked w = (sectionAction (k := K₀) (A := A₀) (d := d₀) E P q O).smul p (B.marked z) := by
  obtain ⟨j,hj,rfl⟩ := ht
  have : IsAffineHom (J₁).X.hom :=
    MorphismProperty.pullback_snd (P := @IsAffineHom) _ d₀
      (MorphismProperty.pullback_snd (P := @IsAffineHom) J.X.hom a.left inferInstance)
  have : Flat (J₁).X.hom :=
    inferInstanceAs (Flat (pullback.snd (pullback.snd J.X.hom a.left) d₀))
  have : LocallyOfFinitePresentation (J₁).X.hom :=
    inferInstanceAs (LocallyOfFinitePresentation (pullback.snd (pullback.snd J.X.hom a.left) d₀))
  have : IsCommMonObj (J₁).X :=
    inferInstanceAs (IsCommMonObj ((CommGroupScheme.baseChange d₀).obj (centralizer X J a)).X)
  have : IsSeparated (D₀).V.hom := by
    have : IsAffineHom (D₀).V.hom := MorphismProperty.pullback_snd (P := @IsAffineHom)
      (fieldSpace a χ h).hom d₀ inferInstance
    infer_instance
  have : IsSeparated (𝟙_ (Over (Spec (CommRingCat.of (PowerSeries K₀))))).hom :=
    inferInstanceAs (IsSeparated (𝟙 (Spec (CommRingCat.of (PowerSeries K₀)))))
  exact B.springerEquiv_translate (B₀) t j hj z w hw

variable {rs : C.left.Opens} (he : E.IsGerbePresentation O)
  (hu : χ.left ⁻¹ᵁ rs ≤ O) (hi : Set.range (FamilyDisc.discMap X x (CommAlgCat.of k k) (δ x) ≫ a.left) ⊆ rs)

/-- Coordinates at an unmarked disc whose characteristic lies in the regular open. -/
def unmarked : {z // keep z} ≃ localLabel X R₀ δ a J x := awayEquiv E r₀ O he hu hi B

theorem unmarked_unit (z : {z // keep z}) :
    B.unmarked E he hu hi z = 1 ↔ z.val = QuotientGroup.mk 1 :=
  awayEquiv_unit E r₀ O he hu hi B z

theorem unmarked_translate (t : T) (p : localLabel X R₀ δ a J x) (ht : B.Represents E t p)
    (z w : {z // keep z}) (hw : w.val = t • z.val) :
    B.unmarked E he hu hi w = p * B.unmarked E he hu hi z := by
  obtain ⟨j,hj,rfl⟩ := ht
  exact awayEquiv_translate E r₀ O he hu hi B t j hj z w hw

end ClosedDiscChart
end Langlands.Ngo.Hitchin.DiscProduct
