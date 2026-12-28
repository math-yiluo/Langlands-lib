import Langlands.Geometry.Building.Kottwitz.TorusCocharacterTower

/-! # Kottwitz images of cocharacters evaluated at roots of unity -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.TorusPointsTensorGalois
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo
open Geometry.Building Geometry.Building.Kottwitz
universe u

/-- Test the geometric Kottwitz class of a torsion point by the divided
Galois differences of a cocharacter representing the point over a splitting field. -/
def TorsionKottwitzStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (J : CommGroupScheme (Spec (.of F))) (hJ : IsTorus J.toGrp)
    (L : IntermediateField (UnramifiedClosure F) (SeparableClosure F))
    [FiniteDimensional (UnramifiedClosure F) L] [IsGalois (UnramifiedClosure F) L],
    IsSplitTorus (baseChanged F L J).toGrp →
    ∀ (n : ℕ), n ≠ 0 → ∀ (ζ : Lˣ), ζ ^ n = 1 →
    (∀ σ : Gal(L/UnramifiedClosure F), Units.map σ.toMonoidHom ζ = ζ) →
    ∀ (y : cocharacterLattice (baseChanged F L J)) (b : torusKPoints F F J),
      GaloisPoint.relativeExtend F (UnramifiedClosure F) L J.toGrp b =
        GaloisPointComparison.baseChangeCoeffEquiv F L J.toGrp
          (CocharacterUniformizer.cocharacterPoints L (baseChanged F L J) y ζ) →
      ∀ H : AddSubgroup (TorusTarget F F J),
        (∀ σ : Gal(L/UnramifiedClosure F), ∃ d : cocharacterLattice (baseChanged F L J),
          n • d = cocharacterLattice.galoisRepresentation F L J (σ.restrictScalars F) y - y ∧
          inertiaProjection F (UnramifiedClosure F) (SeparableClosure F)
            (cocharacterLattice.galoisRepresentation F (SeparableClosure F) J)
            (extendGeometricCocharacters F L (SeparableClosure F) J d) ∈ H) →
        (torusKottwitz F F J hJ b).toAdd ∈ H

end Langlands.Ngo
