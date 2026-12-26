import Langlands.Stabilization.Elliptic.GaloisTransfer.TripleSection
import Langlands.Stabilization.Singular.GeometricTwistProof
import Langlands.Stabilization.Singular.InnerFundamentalProof
import Langlands.Stabilization.Singular.CentreTransportProof

/-! # The elliptic coefficient for an inner form -/

namespace Langlands.Stabilization.Elliptic.GaloisTransfer

set_option autoImplicit false

/-- The coefficient of an elliptic triple uses the relative Tamagawa factor of the
original group, even when the ambient dual model is given for its quasi-split form. -/
theorem regularCoefficient : RegularCoefficientStatement := by
  apply regularCoefficient_of_groupTau
  intro F _ _ G S b
  have htw := (Singular.GeometricTwist.geometricTwist F S.J G
    S.quasi.isConnectedReductive S.reductive S.e).1
  obtain ⟨-, e, he, -⟩ := Singular.innerFundamental.{0} F (AlgebraicClosure F) S.J G
    b S.a S.e.ψ.toBaseChangeIso htw
  let L : (centreAction b).Equiv (centreAction S.a) :=
    Representation.Equiv.mk e (fun σ => LinearMap.ext (he.2 σ))
  exact (Singular.centreTransport F _ _ (centreAction b) (centreAction S.a)
    (centreAction_open b) (centreAction_open S.a) L).2.2.symm

end Langlands.Stabilization.Elliptic.GaloisTransfer
