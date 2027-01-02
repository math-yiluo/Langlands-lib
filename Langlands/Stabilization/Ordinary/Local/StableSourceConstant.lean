import Langlands.Stabilization.Local.Weighted.StableCentral

/-! # Constant terms on the stable quotient of the source test space -/

open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.GeometricTransfer
open Langlands.Stabilization.Local.Weighted Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped CategoryTheory.MonObj Langlands.Endoscopy.SimultaneousTransfer.PointInstances

set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary.Local

/-- Stable evaluation commutes with the source constant term on common regular
classes. It follows that constant terms preserve stable kernels and dualize
on stable distributions. -/
def StableSourceConstantStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (X M : SourceSpace F)
    (L : SourceLevi X M) (laws : DescentLaws.{0}),
    (∀ (R : StableSource X) (S : StableSource M),
      let K := stableKernel X.tests (sourceRows X R)
      let H := stableKernel M.tests (sourceRows M S)
      let r := stableRow X.tests (sourceRows X R)
      let s := stableRow M.tests (sourceRows M S)
      (∀ i : L.L.regular, ∀ f, s i.val (L.constant laws f) = r (L.L.ambient i) f) ∧
      (∀ f, L.constant laws f ∈ H ↔ ∀ i : L.L.regular, r (L.L.ambient i) f = 0) ∧
      K ≤ H.comap (L.constant laws) ∧
      ∀ δ ∈ stableDual M.tests (sourceRows M S),
        (L.constant laws).dualMap δ ∈ stableDual X.tests (sourceRows X R)) ∧
    ∀ (t : LocalTriplet X) (S : StableInputs t L), S.ConstantStable laws

end Langlands.Stabilization.Ordinary.Local
