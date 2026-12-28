import Langlands.Stabilization.Singular.IntegralPosition
import Langlands.Endoscopy.Weighted.LiePinnedModel

/-! # Ramified spherical cancellation in an integral pinning -/

noncomputable section
open CategoryTheory AlgebraicGeometry Multiplicative
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Stabilization.Singular
open GroupScheme hiding geometricPoint
open TwistedElliptic (Geom Gal geometricPoint)
open Geometric.Descent Langlands.AlgebraicGeometry.PointTopology
open GroupScheme.AlgebraicFundamentalGroup GroupScheme.TorusPointsTensorGalois
open Endoscopy.LocalDuality Endoscopy.StableOrbit Endoscopy.Weighted
open Endoscopy Endoscopy.Nonstandard Endoscopy.ConnectedCentreDatum
open LieTorusTwist LieLatticePoints Langlands.Ngo Ramification.Local GeometricLie
set_option autoImplicit false
set_option maxHeartbeats 1800000

/-- A single rational automorphism acting by a geometric point of the pinned torus
preserves the level and gives cancellation for every bi-invariant function. -/
def HasModelCancellation {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (M : DiagramPinned F (AlgebraicClosure F)) (hG : IsConnectedReductive M.group)
    (N : IntegralModel ↥𝒪[F] F M.group) (x : rationalPoints M.group)
    (hx : IsConnectedReductive (fullCentralizer hG x).group)
    (κ : fixedDual (fundamentalGroupGalois F (fullCentralizer hG x).group (AlgebraicClosure F) hx)) : Prop :=
  let G := M.group
  letI : IsAffineHom G.X.hom := hG.isAffineHom
  letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  letI : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
  letI : Smooth G.X.hom := hG.smooth
  letI : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
  let C := RationalClasses (Geom G) (conjugationBase x)
  Finite C ∧ (∃ y, RepresentsLocalClasses x y) ∧
    ∃ (W : C → ℂˣ) (u : G ≅ G), IsSingularWeight hG x hx κ W ∧
      (∀ W', IsSingularWeight hG x hx κ W' → W' = W) ∧
      (∃ t ∈ (geomMap M.pin.inclusion).range, ∀ z, geomMap u.hom z = t * z * t⁻¹) ∧
      (∀ z, rationalPoints.map u.hom z ∈ N.integralPoints ↔ z ∈ N.integralPoints) ∧
      ∀ f : rationalPoints G → ℂ, (∀ k ∈ N.integralPoints, ∀ l ∈ N.integralPoints,
        ∀ z, f (k * z * l) = f z) → ∀ y, RepresentsLocalClasses x y →
        VanishesWithTransport (rationalPoints.map u.hom) y (centralizerSign hG ∘ y) W f

/-- From a pinned integral torus containing the split torus and an elliptic
centralizer torus, obtain one matching over the algebraic closure, valid at
every common finite Galois splitting field for all ramified parameters. -/
def ModelSphericalStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (M : DiagramPinned F (AlgebraicClosure F)) (hG : IsConnectedReductive M.group)
    (N : IntegralModel ↥𝒪[F] F M.group), IsReductive N.group → M.RationalChamber →
    Nonempty (LiePinnedModel M N) →
    ∀ (S : CommGroupScheme (Spec (CommRingCat.of ↥𝒪[F]))), IsSplitTorus S.toGrp →
    ∀ (j : S.toGrp ⟶ N.group), IsClosedSubgroup j →
    IsMaximalSplitTorus
      (T := (CommGroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).obj S)
      ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).map j) →
    IsMaximalSplitTorus (N.genericTorusMap S j) →
    (∃ r, r ≫ M.pin.inclusion = N.genericTorusMap S j) →
    ∀ (x : rationalPoints M.group) (hx : IsConnectedReductive (fullCentralizer hG x).group)
      (a : Choice F (fullCentralizer hG x).group), IsEllipticChoice F (AlgebraicClosure F) a →
    let I := fullCentralizer hG x
    let T := a.torus
    let L := AlgebraicClosure F
    ∃ (g : Geom M.group) (c : baseChanged F L T ≅ baseChanged F L M.pin.torus)
      (A : LieGeometricCoordinates M T),
      ConjugatesTori L (a.inclusion ≫ I.hom) M.pin.inclusion g c ∧ (∀ y, A.ident y ≫ c.hom = y) ∧
      ∀ (E : Type) [Field E] [Algebra F E] [FiniteDimensional F E] [IsGalois F E]
        [Algebra E L] [IsScalarTower F E L] (O : LocalField.TopologicalData F E)
        (h : IsSplitTorus (baseChanged F E T).toGrp)
        (hp : IsSplitTorus (baseChanged F E M.pin.torus).toGrp),
        let U := A.twist h hp
        ∃ hpin : ∀ σ : inertia O F, U.pin σ.val = 1,
          ∀ κ : fixedDual (fundamentalGroupGalois F I.group L hx),
            let s := (U.dualEquiv T h (A.finiteIdent h) (A.coordinates h hp).transport L).symm
              (fixedCentreRestriction F L T a.isMaximal.1 I.group hx a.inclusion κ)
            HasRamifiedInertia O U hpin s → HasModelCancellation M hG N x hx κ

end Langlands.Stabilization.Singular
