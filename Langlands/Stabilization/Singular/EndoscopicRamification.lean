import Langlands.Stabilization.Singular.HyperspecialVanishing
import Langlands.Stabilization.Singular.StarUnramified

/-! # Ramification of a quasi-split group at a matching torus -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Stabilization.Singular
open GroupScheme GroupScheme.TorusPointsTensorGalois
open Endoscopy.LocalDuality Endoscopy.Weighted Endoscopy GeometricLie Ngo
set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- Identify the root datum cut out by the parameter with that of the
endoscopic group at an actual matching torus. The contravariant map on
cocharacters must agree with an isomorphism of tori over the ground field. -/
def HasEndoscopicTorusMatch {F : Type} [Field F] {M : DiagramPinned F (AlgebraicClosure F)}
    {T : CommGroupScheme (Spec (CommRingCat.of F))} (A : LieGeometricCoordinates M T)
    (s : fixedDual (torusAction F (AlgebraicClosure F) T))
    (H : DiagramPinned F (AlgebraicClosure F)) : Prop :=
  ∃ (j : H.pin.torus ≅ T)
    (e : RootPairing.Equiv (kappaRootDatum M.datum (matchedDual A s)) H.pin.rootDatum),
    ∀ y : H.datum.Y, A.ident (e.coweightMap y) =
      y ≫ (CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).map j.hom

/-- When the endoscopic root datum and matching torus are realized, the
Weyl obstruction at inertia detects ramification of the quasi-split group. -/
def EndoscopicRamificationStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (M : DiagramPinned F (AlgebraicClosure F))
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (A : LieGeometricCoordinates M T)
    (s : fixedDual (torusAction F (AlgebraicClosure F) T))
    (H : DiagramPinned F (AlgebraicClosure F)), IsQuasiSplit H.group →
    HasEndoscopicTorusMatch A s H →
    (∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, H.pin.starAction σ = 1 ↔
      ∃ w ∈ dualRootWeyl M.datum (matchedDual A s), ∀ y,
        A.ident (w.val.coweightMap y) = torusAction F (AlgebraicClosure F) T σ⁻¹ (A.ident y)) ∧
    (HasAbsoluteRamification A s ↔ ¬ Conventions.groupUnramified H.group)

end Langlands.Stabilization.Singular
