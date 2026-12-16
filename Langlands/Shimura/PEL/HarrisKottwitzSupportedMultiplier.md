# The multiplier of a supported regular triple

Let the rational algebra be a division algebra and let a regular elliptic
class have a twisted translate in the support of the Hodge test.
`supported_admissible` proves `VirtualAdmissible` for its chosen representative
and the Frobenius extension of the test. This gives the hypotheses for the
virtual occurrence construction for these classes.

The new arithmetic step is to recover the rational multiplier in the form
\(p^r u\), with \(u\) a unit of \(\mathbb Z_{(p)}\). The norm of the twisted
entry is conjugate to the rational entry over the algebraic closure.
`KottwitzTriple.norm_multiplier_value` computes the multiplicative valuation
of its multiplier as the \(r\)-th power of the valuation for the twisted
entry, since every Frobenius factor preserves the valuation. The Hodge
condition gives the latter value as the value of \(p\). After division by
\(p^r\), `primeUnitOfValue` lifts the quotient to a unit by checking
integrality of both it and its inverse. This proves
`KottwitzTriple.exists_unit_multiplier`.

For positivity, `elliptic_multiplier_pos` evaluates the generator of the
field it generates over the centre under a complex embedding. It is nonzero
and its squared norm is the rational multiplier by the elliptic norm formula
from `HarrisKottwitzVirtualHondaTateConjugationProof`. The remaining inputs
come from `HasHodgeTranslate.conditions`, `trivialRegularInvariant`, the test
datum, and the defining properties of the regular elliptic index.
