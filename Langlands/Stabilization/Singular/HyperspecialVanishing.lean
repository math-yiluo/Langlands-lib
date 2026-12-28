import Langlands.Stabilization.Singular.ModelSpherical
import Langlands.Stabilization.Singular.ModelPinning
import Langlands.Stabilization.Singular.EllipticChoice
import Langlands.Stabilization.Geometric.Descent.SemisimpleCentralizer
import Langlands.Galois.Local.SeparableInertiaDefinitions

/-! # The absolute inertia test for signed hyperspecial vanishing -/

noncomputable section
open CategoryTheory AlgebraicGeometry Multiplicative
open scoped CategoryTheory.MonObj ValuativeRel
namespace Langlands.Stabilization.Singular
open GroupScheme GroupScheme.AlgebraicFundamentalGroup GroupScheme.TorusPointsTensorGalois
open TwistedElliptic (Geom)
open Geometric.Descent LocalGalois.Separable
open Endoscopy.LocalDuality Endoscopy.Weighted Endoscopy Endoscopy.Nonstandard
open Endoscopy.ConnectedCentreDatum Langlands.Ngo GeometricLie
set_option autoImplicit false
set_option maxHeartbeats 1600000

section
variable {F : Type} [Field F] {M : DiagramPinned F (AlgebraicClosure F)}
  {T : CommGroupScheme (Spec (CommRingCat.of F))}

/-- Transport an invariant dual element along the geometric identification. -/
def matchedDual (A : LieGeometricCoordinates M T)
    (s : fixedDual (torusAction F (AlgebraicClosure F) T)) : DualTorus M.datum :=
  s.val.comp A.ident.toAddMonoidHom.toMultiplicative

/-- For some inertia element its action on the matching cocharacters cannot be
realized by a Weyl element of the subsystem cut out by the dual parameter. -/
def HasAbsoluteRamification [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (A : LieGeometricCoordinates M T) (s : fixedDual (torusAction F (AlgebraicClosure F) T)) : Prop :=
  ∃ (φ : SeparableClosure F ≃ₐ[F] AlgebraicClosure F) (τ : separableInertia F),
    let σ := (φ.symm.trans τ.val).trans φ
    ¬ ∃ w ∈ dualRootWeyl M.datum (matchedDual A s), ∀ y,
      A.ident (w.val.coweightMap y) = torusAction F (AlgebraicClosure F) T σ⁻¹ (A.ident y)
end

/-- For a fixed reductive model choose the pinning once. For each semisimple
point choose a matching elliptic torus independently of the dual element and
test function. Absolute ramification forces signed spherical vanishing. -/
def HyperspecialVanishingStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (G : GroupScheme (Spec (CommRingCat.of F))) (hG : IsConnectedReductive G),
    HasSimplyConnectedDerivedGroup G →
    ∀ N : IntegralModel ↥𝒪[F] F G, IsReductive N.group →
    letI : IsAffineHom G.X.hom := hG.isAffineHom
    letI : Smooth G.X.hom := hG.smooth
    let L := AlgebraicClosure F
    ∃ p : GaloisPinningData F L G,
      let M : DiagramPinned F L := { group := G, pin := p }
      M.RationalChamber ∧ Nonempty (LiePinnedModel M N) ∧
      ∀ x : rationalPoints G, SemisimplePoint.IsSemisimple x →
        let I := fullCentralizer hG x
        ∃ (hx : IsConnectedReductive I.group) (a : Choice F I.group),
          IsEllipticChoice F L a ∧ IsMaximalTorus (a.inclusion ≫ I.hom) ∧
          (∃ t, rationalPoints.map (a.inclusion ≫ I.hom) t = x) ∧
          ∃ (g : Geom G) (c : baseChanged F L a.torus ≅ baseChanged F L p.torus)
            (A : LieGeometricCoordinates M a.torus),
            ConjugatesTori L (a.inclusion ≫ I.hom) p.inclusion g c ∧
            (∀ y, A.ident y ≫ c.hom = y) ∧
            ∀ κ : fixedDual (fundamentalGroupGalois F I.group L hx),
              HasAbsoluteRamification A
                (fixedCentreRestriction F L a.torus a.isMaximal.1 I.group hx a.inclusion κ) →
              HasModelCancellation M hG N x hx κ

end Langlands.Stabilization.Singular
