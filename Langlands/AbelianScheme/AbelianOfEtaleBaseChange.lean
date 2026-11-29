import Langlands.AbelianScheme.Basic
import Langlands.AbelianScheme.PolarizedFiniteLevel.ZariskiSeparation
import Langlands.GroupScheme.Descent.EtaleReflection
import Langlands.AlgebraicGeometry.GeometricallyConnectedDescent
import Langlands.AlgebraicGeometry.SchemeFlatPropertyDescent

/-! # Abelian schemes detected after a surjective étale base change -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.AbelianScheme

open PolarizedFiniteLevel

/-- Commutativity of a group scheme transfers along an isomorphism of group schemes. -/
theorem isCommMonObj_of_grpIso {S : Scheme.{u}} {G H : GroupScheme S} (e : G ≅ H)
    [IsCommMonObj H.X] : IsCommMonObj G.X := by
  have : IsIso e.hom.hom.hom :=
    inferInstanceAs (IsIso ((Grp.forget _).map e.hom))
  refine ⟨?_⟩
  apply (cancel_mono e.hom.hom.hom).mp
  rw [Category.assoc, IsMonHom.mul_hom, ← BraidedCategory.braiding_naturality_assoc,
    IsCommMonObj.mul_comm]

variable {B U : Scheme.{u}} (p : U ⟶ B) [Etale p] [Surjective p] {A : AbelianScheme U}
  (G : GroupScheme B) (e : (GroupScheme.baseChange p).obj G ≅ A.toGrp)

omit [Etale p] [Surjective p] in
theorem baseChange_hom_eq :
    pullback.snd G.X.hom p = e.hom.hom.hom.left ≫ A.X.hom :=
  (Over.w e.hom.hom.hom).symm

include e in
theorem isCommMonObj_of_etale_baseChange : IsCommMonObj G.X :=
  GroupScheme.isCommMonObj_of_baseChange_of_etale p G (isCommMonObj_of_grpIso e)

include e in
theorem smooth_of_etale_baseChange : Smooth G.X.hom := by
  have : IsIso e.hom.hom.hom.left :=
    inferInstanceAs (IsIso (((Grp.forget _) ⋙ Over.forget _).map e.hom))
  apply GroupScheme.smooth_of_baseChange_of_etale p G
  change Smooth (pullback.snd G.X.hom p)
  rw [baseChange_hom_eq p G e]
  infer_instance

include e in
theorem isProper_of_etale_baseChange : IsProper G.X.hom := by
  have : IsIso e.hom.hom.hom.left :=
    inferInstanceAs (IsIso (((Grp.forget _) ⋙ Over.forget _).map e.hom))
  have : MorphismProperty.DescendsAlong (@IsProper) (@Etale ⊓ @Surjective) :=
    Langlands.AlgebraicGeometry.SchemeFlatPropertyDescent.descendsAlong_etale_surjective _
  have h : IsProper (pullback.snd G.X.hom p) := by
    rw [baseChange_hom_eq p G e]
    infer_instance
  exact MorphismProperty.of_pullback_snd_of_descendsAlong
    (P := @IsProper) (Q := @Etale ⊓ @Surjective) (f := G.X.hom) (g := p)
    ⟨inferInstance, inferInstance⟩ h

omit [Etale p] in
include e in
theorem geometricallyConnected_of_etale_baseChange : GeometricallyConnected G.X.hom := by
  have : IsIso e.hom.hom.hom.left :=
    inferInstanceAs (IsIso (((Grp.forget _) ⋙ Over.forget _).map e.hom))
  have : GeometricallyConnected (pullback.snd G.X.hom p) := by
    rw [baseChange_hom_eq p G e]
    exact (MorphismProperty.cancel_left_of_respectsIso @GeometricallyConnected
      e.hom.hom.hom.left A.X.hom).mpr inferInstance
  exact Langlands.AlgebraicGeometry.geometricallyConnected_of_surjective_baseChange G.X.hom p

/-- A group scheme whose base change along a surjective étale map is isomorphic to an abelian
scheme is an abelian scheme. -/
def ofEtaleBaseChange : AbelianScheme B where
  toGrp := G
  comm := isCommMonObj_of_etale_baseChange p G e
  smooth := smooth_of_etale_baseChange p G e
  proper := isProper_of_etale_baseChange p G e
  geometricallyConnected := geometricallyConnected_of_etale_baseChange p G e

@[simp] theorem ofEtaleBaseChange_toGrp : (ofEtaleBaseChange p G e).toGrp = G := rfl

/-- The base change of `ofEtaleBaseChange p G e` along `p` is isomorphic to `A`, through `e`. -/
def ofEtaleBaseChangeIso : (baseChange p).obj (ofEtaleBaseChange p G e) ≅ A :=
  ofGrpIso e

theorem groupHom_ofEtaleBaseChangeIso_hom :
    groupHom (ofEtaleBaseChangeIso p G e).hom = e.hom :=
  rfl

end Langlands.AbelianScheme
