import Langlands.Stabilization.Local.WeightedPadic.ApartmentChamberFrame
import Langlands.Stabilization.Local.WeightedPadic.ChamberGeometry
import Langlands.Stabilization.Local.WeightedPadic.ProjectedChambers

/-! # Rational chambers with a prescribed fixed apartment -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj RealInnerProductSpace

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme GroupScheme.RealTorusSpace Endoscopy Endoscopy.SimultaneousTransfer
  BruhatTits.Cartan GMFamily
open scoped Endoscopy.SimultaneousTransfer.PointInstances

/-- Chamber geometry retaining the common height projection and the
scheme-theoretic dynamic descriptions of all parabolics. -/
structure ApartmentChambers {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {X M : SourceSpace F} (L : SourceLevi X M)
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ X.G}
    {t : T.toGrp ⟶ M.G} (A : BasedApartmentAction M.α t) {n k : ℕ}
    {D : RationalApartmentMetric X.α i n} (U : RationalFixedApartment D A.σ k) where
  frame : ChamberFrame L U.R (apartmentCenter t U.f)
  geometry : ChamberGeometry frame i t U.f
  orthogonal : ∀ (x : V T) (y : apartmentCenter t U.f),
    ⟪y, frame.project (restrictionEvaluation t x)⟫ = ⟪D.e (U.f y.val), D.e x⟫
  d : ℕ
  projection : FixedCentralProjection t M.α A.σ d
  projected : ProjectedChambers frame i t U.f projection
  dynamic : ∀ S, (geometry.P S).IsDynamic (CommGroupScheme.groupHom (geometry.ξ S) ≫ i)
  fixed : ∀ S, geometry.ξ S ≫ A.σ.hom = geometry.ξ S
  centralizer : ∀ S, (Dynamic.centralizer (CommGroupScheme.groupHom (geometry.ξ S) ≫ i)).IsRepresentedBy
    (L.L.levi ≫ L.L.incl)

/-- For any chosen based action on the Levi torus and fixed apartment
in the ambient group, construct all chamber data before choosing a compact. -/
def ApartmentChamberGeometryStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {X M : SourceSpace F} (L : SourceLevi X M)
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ X.G}
    (t : T.toGrp ⟶ M.G), IsMaximalSplitTorus t → t ≫ L.L.levi ≫ L.L.incl = i →
    ∀ (A : BasedApartmentAction M.α t) {n k : ℕ} (D : RationalApartmentMetric X.α i n)
      (U : RationalFixedApartment D A.σ k), Nonempty (ApartmentChambers L A U)

#check ApartmentChamberGeometryStatement

end Langlands.Stabilization.Local.WeightedPadic
