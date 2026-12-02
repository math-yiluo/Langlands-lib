import Langlands.BaseChange.EllipticSchwartzOrbitalContinuityReduction
import Langlands.BaseChange.EllipticSchwartzOrbitalUniformBoundReduction
import Langlands.BaseChange.EllipticHeckeOrbitalLocalConstancyProof
import Langlands.BaseChange.EllipticSchwartzOrbitalNearbyFinitenessProof

/-! # Local boundedness and continuity of elliptic orbital integrals of Schwartz functions -/

namespace Langlands.BaseChange

universe u

/-- **Local boundedness and continuity of elliptic orbital integrals of Schwartz functions on
`GL_n`** (Clozel 1991, §2, Theorem 2 and Proposition 2, at a regular elliptic point).
Local constancy of the orbital integrals of compactly supported bi-invariant functions
(`ellipticHeckeOrbitalLocalConstancy`) and the existence of nearby points where the majorant
`Ξ (1 + σ)^(-r)` has a finite orbital integral (`ellipticSchwartzOrbitalNearbyFiniteness`) give a
uniform bound for the orbital integrals of the majorant
(`ellipticSchwartzOrbitalUniformBoundReduction`), and the bound gives the proposition
(`ellipticSchwartzOrbitalContinuityReduction`). -/
theorem ellipticSchwartzOrbitalContinuity : EllipticSchwartzOrbitalContinuityStatement.{u} :=
  ellipticSchwartzOrbitalContinuityReduction
    (ellipticSchwartzOrbitalUniformBoundReduction ellipticHeckeOrbitalLocalConstancy
      ellipticSchwartzOrbitalNearbyFiniteness)

end Langlands.BaseChange
