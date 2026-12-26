# The period in central character projection

Arthur, *A stable trace formula II*, §2, pp. 23–24, integrates over
\(Z_{S,o}\backslash Z_S^1\) in (2.5)–(2.7). `CentralPeriod` records a
component, levels hyperspecial outside \(S\), the archimedean inclusion,
and triviality of the character on bounded local points outside \(S\).
`normOne` is the kernel of the sum of the local heights of the torus.

`unit_height` applies the adelic product formula to a rational central
unit. The local components outside \(S\) lie in compact subgroups, so
the sum on \(S\) is already zero. This defines `diagonal`. Its range
is the subgroup divided out in `space`. Since the torus is commutative
the coset convention makes no difference. The central unit character
identity gives `weight_unit`, hence independence of representatives in
`weight_eq` and descent of \(\zeta_S\) in `character`.

`Volume` takes a Haar measure on this quotient with the Borel structure
from the local point topologies, the subgroup and the quotient topology.
The normalization is an input. `Volume.Integrates` requires the integrand
on \(Z_S^1\) to descend pointwise to an integrable function whose integral
has the specified value. The integrand includes any character factor.
The lemmas give periodicity, uniqueness by surjectivity, substitution,
subtraction and finite weighted summation by linearity of the integral.
No projection identity for a trace distribution is assumed here.
