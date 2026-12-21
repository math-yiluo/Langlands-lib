import Langlands.Endoscopy.GenericIntertwining.ClassicalProductStatement
import Langlands.Endoscopy.GenericIntertwining.NormalizedProductOnProof
import Langlands.Endoscopy.GenericIntertwining.PadicClassicalProof

/-! # The product of normalized Weyl operators for p-adic classical groups -/

namespace Langlands.Endoscopy.GenericIntertwining

universe u v l g d

/-- AGIKMS §A.6 at one parameter. The left cocycle on the pullbacks and the two
same-Levi identities give the product formula with the classical factors. -/
theorem classicalProduct : ClassicalProductStatement.{u, v, l, g, d} := by
  classical
  intro p _ F e ε hε E ψ μ w hw Φ k n L M N hL a b P x c A R hP hR J K _ _ G _ _ _ _
    U D D' D'' h r s t q V _ _ π Rπ Rπ' hπ hmult hconj B
  exact normalizedProductOn q.p π Rπ Rπ' B.first B.second B.direct hmult hconj
    (padicClassical F e ε hε E ψ μ w hw Φ L M N hL a b P x c A R hP hR J h q
      q.p.transports_pullback s.transports_pullback t.transports_pullback π hπ)

end Langlands.Endoscopy.GenericIntertwining
