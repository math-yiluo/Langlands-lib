import Langlands.Endoscopy.TwistedTransferFactor.GeometricProjection
import Langlands.GroupScheme.Reductive.Pinning

/-! # Transport from a rational maximal torus to a geometric pinning -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme AlgebraicFundamentalGroup LocalDuality
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

section
variable {F K : Type u} [Field F] [Field K] [Algebra F K] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom]
local notation "bc" => GroupScheme.baseChange (algebraBaseMap F K)
local notation "cb" => CommGroupScheme.baseChange (algebraBaseMap F K)

/-- A rational maximal torus carried by conjugation to the pinned torus.
The cocharacter action is transported from this rational form. -/
structure DiagramTransport (P : SplitPinning ((bc).obj G)) (x : rationalPoints ((bc).obj G))
    (ρ : Representation ℤ (K ≃ₐ[F] K) (cocharacterLattice P.torus)) where
  S : CommGroupScheme (Spec (CommRingCat.of F))
  i : S.toGrp ⟶ G
  maximal : IsMaximalTorus i
  e : (cb).obj S ≅ P.torus
  square : (bc).map i ≫ (((bc).obj G).innerIso x).hom = CommGroupScheme.groupHom e.hom ≫ P.inclusion
  action : ∀ σ (y : cocharacterLattice ((cb).obj S)),
    ρ σ (y ≫ e.hom) = torusAction F K S σ y ≫ e.hom

end

/-- Both the fundamental group projection and the map from any rational torus
in the same geometric square intertwine the Galois actions. -/
def DiagramTransportStatement : Prop :=
  ∀ {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] (hG : IsConnectedReductive G),
    let B := GroupScheme.baseChange (algebraBaseMap F K)
    let C := CommGroupScheme.baseChange (algebraBaseMap F K)
    ∀ {P : SplitPinning (B.obj G)} {x : rationalPoints (B.obj G)}
      {ρ : Representation ℤ (K ≃ₐ[F] K) (cocharacterLattice P.torus)} (U : DiagramTransport P x ρ),
      (∀ π, IsGeometricProjection hG P.inclusion π → ∀ σ y,
        π (ρ σ y) = fundamentalGroupGalois F G K hG σ (π y)) ∧
      ∀ (I : CommGroupScheme (Spec (CommRingCat.of F))) (f : I.toGrp ⟶ G) (j : C.obj I ⟶ P.torus),
        B.map f ≫ ((B.obj G).innerIso x).hom = CommGroupScheme.groupHom j ≫ P.inclusion →
        (∃! r : I ⟶ U.S, CommGroupScheme.groupHom r ≫ U.i = f ∧ C.map r ≫ U.e.hom = j) ∧
        ∀ σ (y : cocharacterLattice (C.obj I)), ρ σ (y ≫ j) = torusAction F K I σ y ≫ j

end Langlands.Endoscopy.TwistedTransferFactor
