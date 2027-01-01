import Langlands.Stabilization.Local.WeightedPadic.ApartmentChamberGeometry

/-! # Compatible fixed apartments and heights for nested Levi groups -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj RealInnerProductSpace

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme GroupScheme.RealTorusSpace Endoscopy Endoscopy.SimultaneousTransfer
open scoped Endoscopy.SimultaneousTransfer.PointInstances

/-- A based action in the smaller Levi admits coordinates in the same metric
with the same restricted root set, unchanged on the larger Levi's central
flat. In these coordinates the two height maps are related by projection. -/
def NestedApartmentStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {X M N : SourceSpace F} (L : SourceLevi X M)
    (Q : SourceLevi M N) {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {i : T.toGrp ⟶ X.G} {t : T.toGrp ⟶ M.G} {s : T.toGrp ⟶ N.G}
    (A : BasedApartmentAction M.α t) (B : BasedApartmentAction N.α s) {n k : ℕ}
    {D : RationalApartmentMetric X.α i n} (U : RationalFixedApartment D A.σ k)
    (C : ApartmentChambers L A U), IsMaximalSplitTorus s → s ≫ Q.L.levi ≫ Q.L.incl = t →
    ∃ W : RationalFixedApartment D B.σ k, W.R = U.R ∧
      (∀ y ∈ apartmentCenter t U.f, U.f y = W.f y) ∧
      apartmentCenter t U.f ≤ apartmentCenter s W.f ∧
      ∀ {P : SourceLevi X N} (J : ApartmentChambers P B W) (m : rationalPoints N.G),
        C.frame.height (Q.L.chart.i m) =
          (apartmentCenter t U.f).orthogonalProjectionOnto (J.frame.height m).val

#check NestedApartmentStatement

end Langlands.Stabilization.Local.WeightedPadic
