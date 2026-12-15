# The compact Cartan criterion for connected semisimple groups

`Langlands.RealReductive.semisimpleDiscreteSeriesExistence` proves
`SemisimpleDiscreteSeriesExistenceStatement.{u, v, w} R`. For a connected
linear real reductive group with trivial Lie radical and finite centre,
the criterion applies to every Borel structure and Haar measure on `G`.
The representation is irreducible and unitary, and all its Hilbert matrix
coefficients must be square integrable.

The proof supplies the three inputs of `semisimpleDiscreteSeriesExistenceReduction`.
Connectedness and the vanishing of the split central Lie algebra give
`R.zeroGroup = ⊤`. The reduction pulls the given measure back to this
subgroup and uses `discreteSeriesHilbertCoefficients` to pass between the
Hilbert coefficient condition on `G` and `IsDiscreteSeries` on the subgroup.

* For necessity, choose a nonzero `K`-finite vector `x` by density.
  By `discreteCoefficientCuspidality` the inverse diagonal coefficient
  $g \mapsto \langle x,\pi(g^{-1})x\rangle$ is a cusp form. Its value at
  the identity is $\|x\|^2$. The first conclusion of `cuspidalRegularMoment`
  therefore gives a compact Cartan.
* For sufficiency, choose positive roots on the compact Cartan. Their
  half-sum $\rho$ is regular, and the trivial character realizes the shifted
  weight $\rho-\rho=0$. The realization clause of
  `semisimpleDiscreteSeriesParametrization` supplies the discrete series
  at this parameter.

Harish-Chandra, *Discrete Series for Semisimple Lie Groups II* (1966), §39,
Theorem 13, printed p. 90, assumes acceptability and formulates the criterion
as equality of the ranks of `G` and `K`. Here `HasCompactCartan` asks for a
Cartan subalgebra contained in the compact Lie algebra. The shifted weight
condition avoids assuming integrality of $\rho$ on the original group.
Compare Wallach, *Real Reductive Groups I* (1988), §7.7.1, printed p. 259,
for the cusp coefficient argument and the compact Cartan formulation when
$G={}^0G$.
