import Langlands.Ngo.UnramifiedSectionFrame
import Langlands.Ngo.Local.GeometricArcCentre

/-! # Central representatives for an integral Kostant section -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme Langlands.Endoscopy Langlands.Endoscopy.Nonstandard
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Ngo
open ToralTwist Nonstandard Nonstandard.ReductiveLieOrbit
universe u i y
attribute [local instance] PinnedOrbit.affine

open LocalGalois.Separable GroupScheme.GaloisPointComparison Opposite
attribute [local instance] finite_weylGroup

/-- Starting from the split geometric centre calculation, obtain central torsion
representatives in each geometric chart whose frame extends to the unramified integers. -/
def KostantCentralRepresentativesStatement : Prop :=
  Local.GeometricArcCentreStatement.{u,u} →
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {D : BasedDatum.{i,u,y}} {k : Type u} [Field k] [Finite k] [Algebra k ↥𝒪[F]]
    (_hg : GoodCharacteristic k D.base)
    {ρ : EtaleRightTorsor (Spec (.of ↥𝒪[F])) (basedAutomorphisms D.datum D.base)}
    {A : ToralTwist (Spec.algebraMap k ↥𝒪[F]) ρ (basedAutomorphisms D.datum D.base).subtype}
    {W : A.Weyl} {c : Over.mk (Spec.algebraMap ↥𝒪[F] F) ⟶ A.base.bundle}
    {J : CameralTorus W c} (_hJ : IsTorus J.group.toGrp) {s : ReductiveLieOrbit J.group}
    {P : PinnedOrbit (A := D) A (J := J) s} (K : KostantOrbit P)
    (a : Over.mk (𝟙 (Spec (.of ↥𝒪[F]))) ⟶ A.base.bundle)
    (ha : c.left = Spec.algebraMap ↥𝒪[F] F ≫ a.left)
    (hf : IsAffineHom K.pair.centralizer.X.hom) (hs : Smooth K.pair.centralizer.X.hom),
    let N := K.sectionModel a ha hf hs
    ∀ (M : IntegralModel ↥𝒪[F] F J.group.toGrp) [GeometricallyConnected M.group.X.hom]
      (φ : M.Hom N (𝟙 _)), IsRelativeIdentityComponent N.group φ.hom →
    ∀ (t : ρ.F.obj (op (Over.mk (unramifiedDisc F).left)))
      (x : LiftOver c (Over.mk (algebraBaseMap F (SeparableClosure F))))
      (C : J.LatticeChart (algebraBaseMap F (SeparableClosure F))
        (ρ.F.map (unramifiedGenericPoint F).op t) x),
      HasCentralRepresentatives (J := J.group) D C.cochar M N

end Langlands.Ngo
