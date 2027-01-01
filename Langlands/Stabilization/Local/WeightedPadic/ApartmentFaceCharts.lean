import Langlands.Stabilization.Local.WeightedPadic.ApartmentChamberGeometry
import Langlands.Stabilization.Local.WeightedPadic.ApartmentRadicals

/-! # All rational charts in a face of a fixed apartment -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer GMFamily
open scoped Endoscopy.SimultaneousTransfer.PointInstances

universe v

/-- A rational realization with the prescribed heights and compatible compact
admits face charts with the same ambient family of root groups. -/
def ApartmentFaceChartsStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X N : SourceSpace F} {P : SourceLevi X N}
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ X.G} {t : T.toGrp ⟶ N.G}
    {A : BasedApartmentAction N.α t} {n k : ℕ} {D : RationalApartmentMetric X.α i n}
    {U : RationalFixedApartment D A.σ k} (C : ApartmentChambers P A U)
    {K : Subgroup (rationalPoints X.G)}, SemistandardCompact i K →
    (∀ (ζ : cocharacterLattice T) {H : GroupScheme (Spec (CommRingCat.of F))}
      [IsAffineHom H.X.hom] (j : H ⟶ X.G) (s : T.toGrp ⟶ H),
      (Dynamic.centralizer (CommGroupScheme.groupHom ζ ≫ i)).IsRepresentedBy j →
      s ≫ j = i → SemistandardCompact s (K.comap (rationalPoints.map j))) →
    ∀ {E : Type v} [AddCommGroup E] [Module ℝ E] {Γ : AddSubgroup E}
      {d : Weighted.HeightImage N.α ≃+ Γ} (B : RationalChambers P d U.R (apartmentCenter t U.f)),
      (B.chart B.A.base).L.chart.K = K →
      (∀ m, B.realize (d ((Weighted.twistedHeight N.α).height m)).val = C.frame.height m) →
      ∀ S ∈ faces U.R (apartmentCenter t U.f),
        Nonempty (RationalFaceCharts B (apartmentRootGroups i U.f) S)

#check ApartmentFaceChartsStatement

end Langlands.Stabilization.Local.WeightedPadic
