import Langlands.Representation.Aubert.Connected.BernsteinAction
import Langlands.Representation.Aubert.Connected.FiniteParabolic

/-! # Normalized parabolic comparisons for regular Ext -/

noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false
universe u v
open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj

namespace Langlands.Aubert.General.RationalPointFamily
open GroupScheme SmoothRep
open Langlands.AlgebraicGeometry.PointTopology

/-- The two orientations of both normalized comparisons. Here `i` and `j`
are inductions for opposite parabolics, `r` and `s` their respective Jacquet
functors, and `B` and `b` the ambient and Levi dualities. -/
structure BernsteinParabolicMaps {C : Type*} {M : Type*} [Category* C] [Category* M]
    (B : Cᵒᵖ ⥤ C) (b : Mᵒᵖ ⥤ M) (i j : M ⥤ C) (r s : C ⥤ M) where
  induction : b ⋙ i ≅ j.op ⋙ B
  oppositeInduction : b ⋙ j ≅ i.op ⋙ B
  jacquet : B ⋙ r ≅ r.op ⋙ b
  oppositeJacquet : B ⋙ s ≅ s.op ⋙ b

/-- Use the specified isomorphisms with the composite of the smooth dual
and the covariant action to transport the comparisons. -/
def BernsteinParabolicMaps.ofComparison
    {C : Type*} {M : Type*} [Category* C] [Category* M]
    {B V : Cᵒᵖ ⥤ C} {b v : Mᵒᵖ ⥤ M} {A : C ⥤ C} {a : M ⥤ M}
    {i j : M ⥤ C} {r s : C ⥤ M}
    (e : B ≅ V ⋙ A) (l : b ≅ v ⋙ a)
    (ai : a ⋙ i ≅ j ⋙ A) (aj : a ⋙ j ≅ i ⋙ A)
    (ar : A ⋙ r ≅ s ⋙ a) (as' : A ⋙ s ≅ r ⋙ a)
    (vi : v ⋙ i ≅ i.op ⋙ V) (vj : v ⋙ j ≅ j.op ⋙ V)
    (vr : V ⋙ r ≅ s.op ⋙ v) (vs : V ⋙ s ≅ r.op ⋙ v) :
    BernsteinParabolicMaps B b i j r s where
  induction := Functor.isoWhiskerRight l i ≪≫ Functor.isoWhiskerLeft v ai ≪≫
    Functor.isoWhiskerRight vj A ≪≫ Functor.isoWhiskerLeft j.op e.symm
  oppositeInduction := Functor.isoWhiskerRight l j ≪≫ Functor.isoWhiskerLeft v aj ≪≫
    Functor.isoWhiskerRight vi A ≪≫ Functor.isoWhiskerLeft i.op e.symm
  jacquet := Functor.isoWhiskerRight e r ≪≫ Functor.isoWhiskerLeft V ar ≪≫
    Functor.isoWhiskerRight vs a ≪≫ Functor.isoWhiskerLeft r.op l.symm
  oppositeJacquet := Functor.isoWhiskerRight e s ≪≫ Functor.isoWhiskerLeft V as' ≪≫
    Functor.isoWhiskerRight vr a ≪≫ Functor.isoWhiskerLeft s.op l.symm

/-- Existence of all four comparisons on the finite-length categories of a
connected reductive group and its standard Levi scheme. -/
def RationalBernsteinParabolicStatement : Prop :=
  ∀ (k : Type u) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (G : GroupScheme (Spec (CommRingCat.of k)))
    (hG : IsConnectedReductive G) (T : CommGroupScheme (Spec (CommRingCat.of k)))
    (i : T.toGrp ⟶ G) (ν : cocharacterLattice T) (hi : IsMaximalSplitTorus i)
    (hν : haveI := hG.isAffineHom; IsGenericCocharacter i ν) (K : Finset (aubertRoots hG i ν)),
    haveI := hG.isAffineHom
    let hL := aubertLeviScheme_isConnectedReductive hG i ν hi hν K
    let j := leviAubertTorus hG i ν K
    let hj := leviAubertTorus_isMaximalSplitTorus hG i ν hi K
    ∀ (hfin : RationalRegularExtFiniteLength.{u,v} hG)
      (hlev : RationalRegularExtFiniteLength.{u,v} hL),
      Nonempty (BernsteinParabolicMaps (rationalBernsteinAction hG i hi hfin)
        (rationalBernsteinAction hL j hj hlev)
        (Connected.Finite.induction hG i ν hi hν K)
        (Connected.Finite.oppositeInduction hG i ν hi hν K)
        (Connected.Finite.jacquet hG i ν hi hν K)
        (Connected.Finite.oppositeJacquet hG i ν hi hν K))

end Langlands.Aubert.General.RationalPointFamily
