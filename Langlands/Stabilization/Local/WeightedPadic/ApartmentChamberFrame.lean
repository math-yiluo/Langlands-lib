import Langlands.Stabilization.Local.WeightedPadic.ChamberSystem
import Langlands.Stabilization.Local.WeightedPadic.RationalFixedApartment
import Langlands.Stabilization.Local.WeightedPadic.CentralApartmentPairing

/-! # Chamber coordinates in a prescribed fixed apartment -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj RealInnerProductSpace

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme GroupScheme.RealTorusSpace Endoscopy Endoscopy.SimultaneousTransfer
  BruhatTits.Cartan GMFamily
open scoped Endoscopy.SimultaneousTransfer.PointInstances

/-- The inverse image of the central directions of the group containing the torus. -/
def apartmentCenter {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (t : T.toGrp ⟶ G) {B : Type} [AddCommGroup B] [Module ℝ B] (f : B →ₗ[ℝ] V T) :
    Submodule ℝ B := (relativeCentralDirections t).comap f

/-- In the given metric and apartment, one can choose Levi height coordinates
realizing character evaluation and orthogonal projection from the full torus. -/
def ApartmentChamberFrameStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {X M : SourceSpace F} (L : SourceLevi X M)
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ X.G}
    (t : T.toGrp ⟶ M.G), IsMaximalSplitTorus t → t ≫ L.L.levi ≫ L.L.incl = i →
    ∀ (A : BasedApartmentAction M.α t) {n k : ℕ} (D : RationalApartmentMetric X.α i n)
      (U : RationalFixedApartment D A.σ k),
      ∃ C : ChamberFrame L U.R (apartmentCenter t U.f),
        (∀ χ y, C.pair χ y = restrictionEvaluation t (U.f y.val) χ.val) ∧
        ∀ (x : V T) (y : apartmentCenter t U.f),
          ⟪y, C.project (restrictionEvaluation t x)⟫ = ⟪D.e (U.f y.val), D.e x⟫

#check ApartmentChamberFrameStatement

end Langlands.Stabilization.Local.WeightedPadic
