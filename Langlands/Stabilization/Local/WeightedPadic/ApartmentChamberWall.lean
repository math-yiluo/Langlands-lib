import Langlands.Stabilization.Local.WeightedPadic.ApartmentChamberFrame
import Langlands.Stabilization.Local.WeightedPadic.ChamberGeometry

/-! # Walls in a fixed split apartment -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj RealInnerProductSpace TensorProduct

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme GroupScheme.RealTorusSpace Endoscopy Endoscopy.SimultaneousTransfer
  BruhatTits.Cartan GMFamily
open scoped Endoscopy.SimultaneousTransfer.PointInstances

/-- Given integral representatives of faces and orthogonal height coordinates,
construct the wall Levi and its height test for any adjacent chambers. -/
def ApartmentChamberWallStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {X M : SourceSpace F} (L : SourceLevi X M)
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ X.G}
    (t : T.toGrp ⟶ M.G), IsMaximalSplitTorus t → t ≫ L.L.levi ≫ L.L.incl = i →
    ∀ (A : BasedApartmentAction M.α t) {n k : ℕ} (D : RationalApartmentMetric X.α i n)
      (U : RationalFixedApartment D A.σ k) (C : ChamberFrame L U.R (apartmentCenter t U.f)),
      (∀ (x : V T) (y : apartmentCenter t U.f),
        ⟪y, C.project (restrictionEvaluation t x)⟫ = ⟪D.e (U.f y.val), D.e x⟫) →
      (∀ {S}, S ∈ faces U.R (apartmentCenter t U.f) →
        ∃ (z : apartmentCenter t U.f) (ζ : cocharacterLattice T),
          U.f z.val = (1 : ℝ) ⊗ₜ[ℤ] ζ ∧ posSet U.R z.val = S ∧
          IsCentral (CommGroupScheme.groupHom ζ ≫ t) ∧ ζ ≫ A.σ.hom = ζ ∧
          (CommGroupScheme.groupHom ζ ≫ t) ≫ M.α.hom = CommGroupScheme.groupHom ζ ≫ t ∧
          RealizesRootSet i U.f S ζ) →
      ∀ (P Q : ↥(parabolics U.R (apartmentCenter t U.f))) (v : apartmentCenter t U.f),
        IsAdjacentAlong U.R (apartmentCenter t U.f) P.val Q.val v →
        ∀ ξ : cocharacterLattice T, ξ ≫ A.σ.hom = ξ →
        (Dynamic.centralizer (CommGroupScheme.groupHom ξ ≫ i)).IsRepresentedBy
          (L.L.levi ≫ L.L.incl) → Nonempty (ChamberWall C i t U.f P Q v ξ)

#check ApartmentChamberWallStatement

end Langlands.Stabilization.Local.WeightedPadic
