# Formal degree normalization of an elliptic test coefficient

The coefficient method for elliptic orthogonality uses an orbital identity
of the kind proved by Clozel, Proposition 5(ii), as formulated in
`BaseChange.OrbitalCoefficientAverage`. This module gives the normalization
for use in the test function criterion for covered groups.

`exists_haar_kpWindowCentralMeasure` starts with any Haar measure on the cover.
Its determinant-window pushforward is Haar on the central quotient by
`isHaarMeasure_map_kpDeterminantWindow`. Scaling upstairs by the Haar ratio
on the quotient gives exactly the prescribed measure downstairs. The
modular character of the cover is trivial, giving right invariance as well.

`ellipticTestCoefficient` is $d\,\overline{\ell(\pi(g)v)}$. It is continuous
for admissible $\pi$ because the orbit of $v$ is locally constant. An element
acting by a unitary scalar translates the function by the inverse scalar.
For an irreducible admissible representation of a totally disconnected
locally compact Hausdorff group, smooth dual separation gives a nonzero
pairing, and rescaling the vector makes $\ell(v)=1$.

Suppose $d$ is the formal degree, the character has value $c$ at $\gamma$,
and the unscaled coefficient has orbital integrals with locally bounded
absolute integrals near $\gamma$ and continuous average at $\gamma$.
`integral_ellipticTestCoefficient_centralConj` uses
`BaseChange.integral_orbitalCoefficient_eq_of_tendsto` to evaluate the
unscaled orbital integral as $d^{-1}c$ for the normalized pair.
Conjugating and multiplying by $d$ gives $\bar c$. The local bounds and
continuity are hypotheses of this calculation.
