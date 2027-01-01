import Langlands.Representation.CuspidalSupport.BernsteinData
import Langlands.Representation.Category.Contragredient

/-! # The involution on actual Bernstein inertial classes -/

noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency.types false
universe u v
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Aubert.General.RationalPointFamily
open GroupScheme CuspidalSupport
open Langlands.AlgebraicGeometry.PointTopology

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of k))}

local instance inertiaDual_ambientAffine : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
local instance inertiaDual_ambientTopology : TopologicalSpace (rationalPoints G) := pointTopology
local instance inertiaDual_leviClosed (i : T.toGrp ⟶ G) (ν : cocharacterLattice T)
    (I : Finset (SimpleRoot i ν)) :
    IsClosedImmersion (Standard.leviHom i ν (rootSet i ν I)).hom.hom.left :=
  Standard.isClosedSubgroup_leviHom i ν (rootSet i ν I)
local instance inertiaDual_leviAffine (i : T.toGrp ⟶ G) (ν : cocharacterLattice T)
    (I : Finset (SimpleRoot i ν)) : IsAffine (bernsteinLeviScheme i ν I).X.left :=
  isAffine_of_isAffineHom (Standard.leviHom i ν (rootSet i ν I)).hom.hom.left
local instance inertiaDual_leviTopology (i : T.toGrp ⟶ G) (ν : cocharacterLattice T)
    (I : Finset (SimpleRoot i ν)) : TopologicalSpace (rationalPoints (bernsteinLeviScheme i ν I)) :=
  pointTopology

/-- An involution on the quotient that takes the class of every actual cuspidal
pair to the class of the smooth contragredient on the very same Levi. -/
def IsBernsteinDualityOnInertia {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    [LocallyCompactSpace (rationalPoints G)] [NonarchimedeanGroup (rationalPoints G)]
    {T : CommGroupScheme (Spec (CommRingCat.of k))} (i : T.toGrp ⟶ G) (ν : cocharacterLattice T)
    (family : BernsteinStandardFamily i ν)
    (δ : BernsteinInertialClass.{u,v} i ν family → BernsteinInertialClass.{u,v} i ν family) : Prop :=
  Function.Involutive δ ∧
    ∀ a : BernsteinCuspidalDatum.{u,v} i ν family,
      let e := leviRationalPointHomeomorph i ν a.roots
      haveI : IsTopologicalGroup (rationalPoints (bernsteinLeviScheme i ν a.roots)) :=
        Topology.IsInducing.isTopologicalGroup e.toMulEquiv e.toHomeomorph.isInducing
      ∃ ir cu, δ (bernsteinInertialClass i ν family a) =
        bernsteinInertialClass i ν family ⟨a.roots, a.representation.contragredient, ir, cu⟩

/-- The contragredient of a cuspidal datum descends to an involution on inertia. -/
def RationalBernsteinInertiaStatement : Prop :=
  ∀ (k : Type u) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    [LocallyCompactSpace (rationalPoints G)] [NonarchimedeanGroup (rationalPoints G)]
    (T : CommGroupScheme (Spec (CommRingCat.of k))) (i : T.toGrp ⟶ G) (ν : cocharacterLattice T)
    (family : BernsteinStandardFamily i ν),
    ∃ δ, IsBernsteinDualityOnInertia.{u,max (u+1) v} i ν family δ

end Langlands.Aubert.General.RationalPointFamily
