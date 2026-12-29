import Langlands.Stabilization.Singular.LocalKernelParameter
import Langlands.Stabilization.Singular.RamifiedSpherical

/-! # Fixed representatives and the weight on rational conjugacy classes -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Stabilization.Singular
open GroupScheme GroupScheme.AlgebraicFundamentalGroup Endoscopy.LocalDuality
open Endoscopy.StableOrbit Geometric.Descent TwistedElliptic
set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- Rational classes correspond to the kernel on torsion coinvariants.
The singular weight is evaluation of the character given by the local
parameter class. Two representatives give equal weights exactly when
they have the same class. -/
def LocalWeightParameterStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (G : GroupScheme (Spec (CommRingCat.of F))) (hG : IsConnectedReductive G)
    (x : rationalPoints G) (hx : IsConnectedReductive (fullCentralizer hG x).group),
    let K := AlgebraicClosure F
    let I := fullCentralizer hG x
    let C := RationalClasses (Geom G) (conjugationBase x)
    let A := (reductiveClassesMap F K hx hG I.hom).ker
    let R := LocalParameterQuotient F K hx hG I.hom
    let q := localParameterClass F K hx hG I.hom
    (∃ (d : C ≃ A) (e : R ≃* (A →* ℂˣ)), ∀ κ W,
      IsSingularWeight hG x hx κ W ↔ W = fun c => e (q κ) (d c)) ∧
    (∀ κ, ∃! W, IsSingularWeight hG x hx κ W) ∧
    ∀ κ W, IsSingularWeight hG x hx κ W →
      (∀ κ' W', IsSingularWeight hG x hx κ' W' → (W = W' ↔ q κ = q κ')) ∧
      ∀ z, IsSingularWeight hG x hx (κ * localCentrePullback F K hx hG I.hom z) W

end Langlands.Stabilization.Singular
