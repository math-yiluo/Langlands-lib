# Product measures for special and stable orbital integrals

`Coordinates.localExpansion_of_orbitalPieces` derives the two orbital
formulas of [ArchCentralProductInterpolation](ArchCentralProductInterpolation.md)
from decompositions of the underlying measures and weights. This is an
internal application of change of variables and Fubini to the special and
stable integrals. The decompositions and the local interpolation identities
are hypotheses.

## A finite decomposition

For a finite set of places \(I\) and local point types \(V_i\), a `Piece`
has parameter space \(Y\times\prod_i Z_i\) with the product of
σ-finite measures \(\nu\) and \(\mu_i\). It supplies a tail function
\(c(y)\), weights \(w_i(z_i)\), and points \(p_i(z_i)\in V_i\).
Its `scalar` is \(\int c\,d\nu\). Its `value` at \(i\) on \(f_i\) is
\(\int w_i(z)f_i(p_i(z))\,d\mu_i(z)\).

Given a measure \(dx\) on \(X\), a weight \(w\), and coordinates
\(\pi_i:X\to V_i\), `Piece.Covers` requires a finite family of pieces
with almost everywhere measurable maps \(\phi_j\) to \(X\) such that

* \(dx\) equals the sum of the pushforwards of their product measures,
* on each piece, almost everywhere,
  \(w(\phi_j(y,z))=c_j(y)\prod_i w_{ji}(z_i)\) and
  \(\pi_i(\phi_j(y,z))=p_{ji}(z_i)\) for all \(i\).

`Piece.Covers.expand` assumes integrability of the full weighted product
\(w(x)\prod_i f_i(\pi_i(x))\) for \(dx\). Integrability passes to every
summand. `integral_finsetSum_measure` and `integral_map` pull the integral
back to the pieces. There `Piece.integral` separates the tail by
`integral_prod_mul` and the remaining factors by `integral_fintype_prod_eq_prod`.
The answer is the sum over pieces of the scalar times the product of the
local values. The individual integrals use Lean's total Bochner integral
convention. The theorem does not infer individual integrability from the
integrability of a possibly vanishing product.

## Orbital measures

`Coordinates.SpecialCover` uses the measure of `U.pair.base.dx` on the
enlargement space. The weight from
[SpecialOrbital](../../Stabilization/TwistedElliptic/SpecialOrbital.md)
is the sign times the character pairing. It is multiplied by `srcTail`
at the endpoint, where the source coordinates are also evaluated.

`Coordinates.StableCover` uses `r.dx` on the homogeneous space of the unit
point of [EndoscopicOrbital](../../Stabilization/TwistedElliptic/EndoscopicOrbital.md).
It retains `Kappa.weight` at the trivial character. The target tail and
coordinates are evaluated on the image of the endpoint under the chart
based at the diagonal rational conorm.

`special_expansion` and `stable_expansion` use the integrability clauses of
the corresponding `Good` hypotheses. For every linked pair and every
target orbital datum, `OrbitalPieces` asks for such covers indexed by a
common finite set, equal integrated tails term by term, and simultaneous
regular row interpolation of the two local values at each index and place.
The two covers may use different parameter spaces and measures.

Under `SpecialOrbitalStatement` and `KappaOrbitalStatement`, connected
reductivity, quasi-semisimplicity at the identity and `SplitRegular`,
the requisite integrability follows when every source and target product
in the given coordinates is a test function. Applying the two expansions
and identifying the tail scalars then gives `LocalExpansion` without
assuming either global orbital identity.
