# Assembly of the integral factor comparisons

`kpIntegralFactorAssembly` proves the reduction `KPIntegralFactorAssembly` in ambient rank
$R=r+1$ over a characteristic-zero nonarchimedean local field $F$. Suppose $F$ contains a
primitive $n$th root of unity, $n$ is prime to the residue characteristic and to every
composite integer at most $R$, and $H$ is the Hilbert norm-residue pairing or its inverse.
The conclusion is `KPIntegralFactorComparisons`, under the following two hypotheses.

* In even degree `KPFactorStarSign` identifies the ambient quadratic star sign with the
  product of `kpFactorSign` in the torsion coordinates. A factor contributes $1$ when its
  torsion part has split characteristic polynomial, and the quadratic star sign of the
  factor matrix otherwise. This hypothesis is used only for $R\le 3$ since $4$ would
  otherwise contradict coprimality.
* `KPPrimeFactorUnit` gives the normalized relative unit comparison over degree-one
  extensions $L/F$ in prime rank $d\mid n$ with $d\le R<2d$. It concerns $G=SU$ with
  integral Jordan parts, $S$ of irreducible characteristic polynomial, $S^n=xI$ and
  $G^n$ regular semisimple. On the $U$ side the weight is the inverse of the character
  applied to `kpIntegralHilbertWeight` of the determinant. The coefficient is the Weyl
  factor of $G^n$ times the inverse character of the sign (trivial for odd $n$).
  On the $G$ side the integral is unweighted and its coefficient is the Weyl factor of $G$.

Both hypotheses are inputs to this reduction. Its derivation uses `kpIntegralFactorJordan`
to give the Jordan data in each factor and to separate the split cases from the possible
exceptional factor. Compatible valuations give the same residue characteristic, since the
base residue characteristic still has valuation less than one in the extension. The
sequence of powers converging to the torsion part of $g^n$ maps under the centralizer
isomorphism to a common sequence converging to the scalars $x_i I$. Thus
`kpTorsionCoordinateWeyl_pair` gives the products of the Weyl factors for $g^n$ and $g$.
The determinant correction is trivial by the tame Hilbert symbol on units. The sign
hypothesis in even degree then distributes the remaining coefficient. In a split block
the determinant weight and the assigned sign are trivial, so `kpSplitFactorRelativeUnit`
applies. In the other case irreducibility in prime rank rules out splitting, giving exactly
the sign in `KPPrimeFactorUnit`. These choices realize the common multiplier $z=1$.
