# Scalar translation of concordant tests

`AreConcordant.scalar_translate` transfers concordance to the functions
`δ ↦ φ(z_E δ)` and `γ ↦ f(z^l γ)` for `z ∈ Fˣ`, with the same ambient measures.
Here `z_E` is the scalar given by extension to the cyclic coefficient algebra
`E`. The cyclic matrix norm of `z_E δ` is `z_E^l N(δ)`. Multiplication of an
ordinary argument by `z^l` therefore preserves whether it is a norm. It
also preserves regular semisimplicity.

Centrality and Galois invariance identify the centralizers at the original
and translated points as equal subgroups. The induced quotient equivalences
transport the compatibility identities and turn evaluation on the
translated orbit into evaluation of a translated function on the original
orbit. Applying the two clauses of `AreConcordant` to the translated
arguments proves the assertion. This follows from the cyclic norm identities
in `OrbitalIntegral` and the associated-measure definition of concordance
from Henniart–Lemaire, I.2.5. [Concordance](OrbitalIntegral.md)
