import Langlands.Endoscopy.Transfer.ExponentialOrbital

/-! # Ordinary invariant exponential charts -/

open CategoryTheory AlgebraicGeometry
namespace Langlands.Endoscopy.Transfer.Exponential
open Langlands.GroupScheme
universe u

/-- An ordinary exponential chart on clopen invariant neighborhoods exists in
characteristic zero over any nonarchimedean local field. -/
def InvariantChartStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom], Nonempty (Chart (Iso.refl G))

end Langlands.Endoscopy.Transfer.Exponential
