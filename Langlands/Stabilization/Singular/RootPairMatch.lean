import Langlands.Stabilization.Singular.EndoscopicRamification
import Langlands.Stabilization.TwistedElliptic.EndoscopicRoots

/-! # Endoscopic torus matches from geometric root and coroot pairs -/

noncomputable section
open CategoryTheory AlgebraicGeometry Multiplicative
open scoped CategoryTheory.MonObj
namespace Langlands.Stabilization.Singular
open GroupScheme GroupScheme.TorusPointsTensorGalois
open Endoscopy.LocalDuality Endoscopy.Weighted GeometricLie
open TwistedElliptic TwistedElliptic.GeometricRoot
set_option autoImplicit false
set_option maxHeartbeats 1600000

/-- A maximal torus embedding in the second group cuts out exactly the
ambient root and coroot pairs on which the dual parameter kills the coroot. -/
def IsEndoscopicEmbedding {F : Type} [Field F]
    {G H : GroupScheme (Spec (CommRingCat.of F))} (hG : IsConnectedReductive G)
    (hH : IsConnectedReductive H) {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (i : T.toGrp ⟶ G) (s : fixedDual (torusAction F (AlgebraicClosure F) T))
    (j : T.toGrp ⟶ H) : Prop :=
  IsMaximalTorus j ∧ ∀ p, p ∈ pairs hH j ↔ p ∈ pairs hG i ∧ s.val (ofAdd p.2) = 1

/-- Convert a geometric comparison of pairs into an isomorphism of root
data compatible with the specified coordinates on the matching torus. -/
def RootPairMatchStatement : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (M : DiagramPinned F (AlgebraicClosure F))
    (hG : IsConnectedReductive M.group) (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (i : T.toGrp ⟶ M.group), IsMaximalTorus i →
    ∀ (g : Geom M.group) (c : geometric T ≅ geometric M.pin.torus)
      (A : LieGeometricCoordinates M T), ConjugatesTori (AlgebraicClosure F) i M.pin.inclusion g c →
    (∀ y, A.ident y ≫ c.hom = y) →
    ∀ (s : fixedDual (torusAction F (AlgebraicClosure F) T))
      (H : GroupScheme (Spec (CommRingCat.of F))) (hH : IsConnectedReductive H)
      (j : T.toGrp ⟶ H), IsEndoscopicEmbedding hG hH i s j →
    letI := hH.isAffineHom
    letI := hH.smooth
    ∃ p : GaloisPinningData F (AlgebraicClosure F) H,
      HasEndoscopicTorusMatch A s { group := H, pin := p }

end Langlands.Stabilization.Singular
