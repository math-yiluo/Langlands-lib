import Langlands.Stabilization.Local.WeightedPadic.ApartmentChamberGeometry

/-! # Height coordinates inside an apartment face -/

noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj RealInnerProductSpace TensorProduct

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme GroupScheme.RealTorusSpace Endoscopy Endoscopy.SimultaneousTransfer
  BruhatTits.Cartan GMFamily
open scoped Endoscopy.SimultaneousTransfer.PointInstances

/-- Restrict a projected chamber frame to a face centralizer, preserving the
full heights and realizing a fixed central direction for that face. -/
def ApartmentFaceFrameStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {X Y N : SourceSpace F} {P : SourceLevi X N}
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ X.G} {t : T.toGrp ⟶ N.G}
    {A : BasedApartmentAction N.α t} {n k : ℕ} {D : RationalApartmentMetric X.α i n}
    {U : RationalFixedApartment D A.σ k} (C : ApartmentChambers P A U)
    (Q : SourceLevi Y N) {s : T.toGrp ⟶ Y.G} (j : Y.G ⟶ X.G),
    IsMaximalSplitTorus s → t ≫ Q.L.levi ≫ Q.L.incl = s → s ≫ j = i →
    ∀ (z : apartmentCenter t U.f) (ζ : cocharacterLattice T), U.f z.val = 1 ⊗ₜ[ℤ] ζ →
    (Dynamic.centralizer (CommGroupScheme.groupHom ζ ≫ i)).IsRepresentedBy j →
    let S := posSet U.R z.val
    (∃ J : ChamberFrame Q (leviRoots U.R S) (apartmentCenter t U.f),
      (∀ m, J.height m = C.frame.height m) ∧ ProjectedChambers J s t U.f C.projection) ∧
    (∀ m, (C.frame.height m).val ∈ (faceSpace U.R (apartmentCenter t U.f) S)ᗮ ↔
      (Weighted.twistedHeight Y.α).height (Q.L.chart.i m) = 0) ∧
    ∃ c ∈ Subgroup.center (rationalPoints N.G), rationalPoints.mapEquiv N.α c = c ∧
      Q.L.chart.i c ∈ Subgroup.center (rationalPoints Y.G) ∧ posSet U.R (C.frame.height c).val = S

#check ApartmentFaceFrameStatement

end Langlands.Stabilization.Local.WeightedPadic
