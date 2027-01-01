import Langlands.Representation.Smooth.RenardRegularHeckeProof
import Langlands.Representation.Category.SmoothPartAdjunction
import Langlands.Representation.CompactCoefficient.AllProjectiveLifting
import Langlands.Representation.Induction.OpenAdjunction
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.CategoryTheory.Abelian.RightDerived
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-! # Smooth Hom and Ext into the regular bimodule -/

noncomputable section
set_option maxHeartbeats 320000
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory Opposite
open Langlands.HarmonicAnalysis Langlands.HarmonicAnalysis.GroupAction
universe u v

namespace Langlands.SmoothRep

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The remaining action on all left intertwiners, before taking smooth vectors. -/
def regularHomAction (X : SmoothRep.{0,u,v} ℂ G) :
    Representation ℂ G (X.representation.IntertwiningMap leftTests) where
  toFun g := {
    toFun f := {
      toLinearMap := (rightTests g).comp f.toLinearMap
      isIntertwining' h := LinearMap.ext fun x => by
        change rightTests g (f (X.representation h x)) = leftTests h (rightTests g (f x))
        rw [f.isIntertwining, leftTests_rightTests] }
    map_add' f t := Representation.IntertwiningMap.ext (LinearMap.ext fun x =>
      map_add (rightTests g) (f x) (t x))
    map_smul' c f := Representation.IntertwiningMap.ext (LinearMap.ext fun x =>
      map_smul (rightTests g) c (f x)) }
  map_one' := LinearMap.ext fun f => Representation.IntertwiningMap.ext (LinearMap.ext fun x => by
    change rightTests (1 : G) (f x) = f x
    rw [map_one]; rfl)
  map_mul' g h := LinearMap.ext fun f => Representation.IntertwiningMap.ext (LinearMap.ext fun x => by
    change rightTests (g * h) (f x) = rightTests g (rightTests h (f x))
    rw [map_mul]; rfl)

@[simp] theorem regularHomAction_apply (X : SmoothRep.{0,u,v} ℂ G) (g : G)
    (f : X.representation.IntertwiningMap leftTests) (x : X) (y : G) :
    regularHomAction X g f x y = f x (y * g) := rightTests_apply g (f x) y

/-- Pullback along an arbitrary morphism of smooth representations. -/
def regularPrecomp {X Y : SmoothRep.{0,u,v} ℂ G} (a : X ⟶ Y) :
    (regularHomAction Y).IntertwiningMap (regularHomAction X) where
  toLinearMap := {
    toFun f := f.comp (hom a)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  isIntertwining' _ := rfl

variable (G)

/-- All intertwiners into the left regular representation, with the commuting
right translations converted to a left action. -/
def regularHomRep : (SmoothRep.{0,u,max u v} ℂ G)ᵒᵖ ⥤ Rep.{max u v} ℂ G where
  obj X := Rep.of (X := X.unop.representation.IntertwiningMap leftTests) (regularHomAction X.unop)
  map {X Y} f := Rep.ofHom (X := X.unop.representation.IntertwiningMap leftTests)
    (Y := Y.unop.representation.IntertwiningMap leftTests)
    (regularPrecomp.{u,max u v} (X := Y.unop) (Y := X.unop) f.unop)
  map_id _ := by rfl
  map_comp _ _ := by rfl

/-- The smooth part of the regular Hom functor. -/
def regularHom : (SmoothRep.{0,u,max u v} ℂ G)ᵒᵖ ⥤ SmoothRep.{0,u,max u v} ℂ G :=
  regularHomRep G ⋙ smoothPartFunctor ℂ G

instance regularHom_additive : (regularHom.{u,v} G).Additive where
  map_add {X Y f g} := by
    apply ObjectProperty.hom_ext
    apply Rep.hom_ext
    refine Representation.IntertwiningMap.ext ?_
    apply LinearMap.ext
    intro (t : smoothVectors (V := X.unop.representation.IntertwiningMap leftTests) (regularHomAction X.unop))
    apply Subtype.ext
    refine Representation.IntertwiningMap.ext ?_
    exact LinearMap.ext fun x => map_add t.val (hom f.unop x) (hom g.unop x)

instance regularHom_linear : (regularHom.{u,v} G).Linear ℂ where
  map_smul {X Y} f c := by
    apply ObjectProperty.hom_ext
    apply Rep.hom_ext
    refine Representation.IntertwiningMap.ext ?_
    apply LinearMap.ext
    intro (t : smoothVectors (V := X.unop.representation.IntertwiningMap leftTests) (regularHomAction X.unop))
    apply Subtype.ext
    refine Representation.IntertwiningMap.ext ?_
    exact LinearMap.ext fun x => map_smul t.val c (hom f.unop x)

variable [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]

/-- Compact induction of the restriction to a compact open subgroup supplies
an ambient projective presentation, without finiteness hypotheses. -/
instance enoughProjectives : EnoughProjectives (SmoothRep.{0,u,max u v} ℂ G) where
  presentation X := by
    obtain ⟨K, -, hK, -⟩ := Hecke.TestFunction.commonCompactOpenBiInvariance G ∅ ⊤
    let : CompactSpace K.toSubgroup := isCompact_iff_compactSpace.mp hK
    let R := Induction.smoothRestriction.{0,u,max u v} ℂ K.toSubgroup
    let adj := Induction.compactInductionAdjunction.{0,u,v} (R := ℂ) K.toSubgroup K.isOpen
    let : R.Faithful := by
      constructor
      intro A B f g h
      apply ObjectProperty.hom_ext
      apply Rep.hom_ext
      apply Representation.IntertwiningMap.ext
      exact LinearMap.ext fun x => congrArg (fun t : R.obj A ⟶ R.obj B => hom t x) h
    have hp : Projective (R.obj X) :=
      CompactCoefficient.projective_of_compactCoefficients _ (fun _ _ _ =>
        (isClosed_tsupport _).isCompact)
    exact ⟨{
      p := _
      f := adj.counit.app X
      projective := adj.map_projective _ hp
      epi := @Adjunction.counit_epi_of_R_faithful _ _ _ _ _ R adj _ X }⟩

/-- The right derived smooth Hom with the left input resolved projectively,
valued in the homotopy category of nonnegative cochain complexes. -/
def regularRHom : (SmoothRep.{0,u,max u v} ℂ G)ᵒᵖ ⥤
    HomotopyCategory (SmoothRep.{0,u,max u v} ℂ G) (ComplexShape.up ℕ) :=
  (regularHom G).rightDerivedToHomotopyCategory

/-- Smooth Ext into the regular bimodule in cohomological degree `n`. -/
def regularExt (n : ℕ) :
    (SmoothRep.{0,u,max u v} ℂ G)ᵒᵖ ⥤ SmoothRep.{0,u,max u v} ℂ G :=
  (regularHom G).rightDerived n

end Langlands.SmoothRep
