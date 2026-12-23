import Langlands.Endoscopy.CoTempered.RationalAubertOppositeInductionTransfer
import Langlands.Representation.Aubert.General.RationalAubertEquivalence

/-! # Equivalences on the concrete finite-length categories of a group and its Levi -/

noncomputable section
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
universe u v

namespace Langlands.SmoothRep
variable {G H : Type u} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]

/-- Restrict change of group along a topological isomorphism to the full
finite-length categories. -/
def finiteLengthPullbackEquivalence (e : H ≃ₜ* G) :
    (finiteLengthProperty.{u,v} G).FullSubcategory ≌
      (finiteLengthProperty.{u,v} H).FullSubcategory :=
  let E := pullbackEquivalence.{u,u,v} e
  CategoryTheory.Equivalence.mk
    (finiteLengthAction E.functor (pullbackFunctor_preservesFiniteLength e))
    (finiteLengthAction E.inverse (pullbackFunctor_preservesFiniteLength e.symm))
    (NatIso.ofComponents (fun A => ObjectProperty.isoMk _ (E.unitIso.app A.obj))
      (fun f => ObjectProperty.hom_ext _ (E.unitIso.hom.naturality f.hom)))
    (NatIso.ofComponents (fun A => ObjectProperty.isoMk _ (E.counitIso.app A.obj))
      (fun f => ObjectProperty.hom_ext _ (E.counitIso.hom.naturality f.hom)))

/-- Change group on both sides of an endofunctor that gives an equivalence
on finite-length objects. -/
theorem isEquivalence_transport (e : H ≃ₜ* G)
    (T : SmoothRep.{0,u,v} ℂ H ⥤ SmoothRep.{0,u,v} ℂ H)
    (ht : PreservesFiniteLength T) (he : (finiteLengthAction T ht).IsEquivalence) :
    (finiteLengthAction (pullbackFunctor e ⋙ T ⋙ pullbackFunctor e.symm)
      ((pullbackFunctor_preservesFiniteLength e).comp
        (ht.comp (pullbackFunctor_preservesFiniteLength e.symm)))).IsEquivalence :=
  let E := finiteLengthPullbackEquivalence.{u,v} e
  (E.trans ((finiteLengthAction T ht).asEquivalence.trans E.symm)).isEquivalence_functor

end Langlands.SmoothRep

namespace Langlands.Aubert.General.RationalPointFamily
open GroupScheme SmoothRep
open Langlands.AlgebraicGeometry.PointTopology
variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]
  {T : CommGroupScheme (Spec (CommRingCat.of k))}
  {G : GroupScheme (Spec (CommRingCat.of k))}

/-- The equivalence on the literal standard Levi, for any allowed order on its roots. -/
theorem rationalLeviAubertAction_isEquivalence (hG : IsConnectedReductive G)
    (i : T.toGrp ⟶ G) (ν : cocharacterLattice T) (hi : IsMaximalSplitTorus i)
    (hν : haveI := hG.isAffineHom; IsGenericCocharacter i ν)
    (K : Finset (aubertRoots hG i ν))
    [LinearOrder (aubertRoots (aubertLeviScheme_isConnectedReductive hG i ν hi hν K)
      (leviAubertTorus hG i ν K) ν)] (hex : RationalAubertExactStatement.{u,v}) :
    haveI := hG.isAffineHom
    letI : TopologicalSpace (RationalPoint k G.X) := pointTopology
    (finiteLengthAction (rationalLeviAubertFunctor.{u,v} hG i ν hi hν K)
      (rationalLeviAubertFunctor_preservesFiniteLength hG i ν hi hν K)).IsEquivalence := by
  let := hG.isAffineHom
  let : TopologicalSpace (RationalPoint k G.X) := pointTopology
  let hr := aubertLeviScheme_isConnectedReductive hG i ν hi hν K
  let := hr.isAffineHom
  let : TopologicalSpace (RationalPoint k (Standard.leviScheme i ν (rootSet i ν K)).X) :=
    pointTopology
  let j := leviAubertTorus hG i ν K
  let hj := leviAubertTorus_isMaximalSplitTorus hG i ν hi K
  let hg := leviAubertTorus_isGenericCocharacter hG i ν hi hν K
  exact isEquivalence_transport (leviRationalPointHomeomorph i ν K)
    (rationalAubertFunctor.{u,v} hr j ν hj hg)
    (rationalAubertFunctor_preservesFiniteLength hr j ν hj hg)
    (rationalAubertAction_isEquivalence hr j ν hj hg hex)

end Langlands.Aubert.General.RationalPointFamily

namespace Langlands.Endoscopy.CoTempered.RationalRealization
open SmoothRep Aubert.General.RationalPointFamily
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : Type u} [Group G] [TopologicalSpace G]

/-- The Aubert action of a rational realization is an equivalence. -/
theorem aubertAction_isEquivalence (D : RationalRealization F G)
    (hex : RationalAubertExactStatement.{u,v}) : D.aubertAction.{u,v}.IsEquivalence :=
  isEquivalence_transport D.equiv D.chart.aubertFunctor.{u,v}
    (rationalAubertFunctor_preservesFiniteLength D.chart.reductive D.chart.i D.chart.ν
      D.chart.maximal D.chart.generic)
    (rationalAubertAction_isEquivalence D.chart.reductive D.chart.i D.chart.ν
      D.chart.maximal D.chart.generic hex)

/-- The same property on the common Levi of the two concrete parabolics. -/
theorem OppositeParabolicData.leviAubertAction_isEquivalence {D : RationalRealization F G}
    (P : D.OppositeParabolicData) [LinearOrder P.LeviRoots]
    (hex : RationalAubertExactStatement.{u,v}) : P.leviAubertAction.{u,v}.IsEquivalence :=
  isEquivalence_transport P.leviEquiv
    (rationalLeviAubertFunctor.{u,v} D.chart.reductive D.chart.i D.chart.ν
      D.chart.maximal D.chart.generic P.K)
    (rationalLeviAubertFunctor_preservesFiniteLength D.chart.reductive D.chart.i D.chart.ν
      D.chart.maximal D.chart.generic P.K)
    (rationalLeviAubertAction_isEquivalence D.chart.reductive D.chart.i D.chart.ν
      D.chart.maximal D.chart.generic P.K hex)

end Langlands.Endoscopy.CoTempered.RationalRealization
