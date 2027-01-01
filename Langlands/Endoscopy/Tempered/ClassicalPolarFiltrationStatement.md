# Polar filtrations at the pinned classical nilpotents

`ClassicalPolarFiltrationStatement` supplies the local nilpotence, rank and
filtration inputs of `MatrixWhittakerGermStatement` in three matrix models.
These are internal consequences of the ordinary filtrations used to compute
the regular coefficients in the comparison of Atobe, Gan, Ichino, Kaletha,
Mínguez and Shin, Appendix D.4, p. 189.

Work over a nonarchimedean local field of characteristic zero with the
specified additive character. In each case the chart contains zero in its
source, takes zero to the identity and agrees there and throughout its
source with matrix exponentiation. The tangent endomorphism is the
commutator with the indicated element. The group and Lie space have the
topological and Borel structures in the statement. The conclusions hold
for every choice of the two Haar measures.

* `SplitPolarFiltration` chooses a nilpotent element in the rational torus
  orbit of the opposite simple sum, independently of the chart and
  measures. For the split symplectic and odd special orthogonal groups of
  rank $n$ the commutator has rank $2n^2$. The form is the trace of the
  product and the character is `SplitBC.whittaker`.
* `EvenPolarFiltration` uses half the shift for the even special orthogonal
  group `evenPoints m d`. The commutator has rank $2m(m+1)$. The character
  is `evenWhittaker` with parameter $c$ and the form is $c$ times the
  specified `lieTrace`.
* `UnitaryPolarFiltration` uses the opposite shift in size $n+1$ over the
  quadratic extension defined by a nonsquare. The rank is $(n+1)n$. It
  uses `unitaryWhittaker` and the unitary `lieTrace` scaled by the same
  parameter $c$.

In particular `PolarFiltration` provides a matching lattice and a
contracting sequence, together with the construction of Whittaker tests
conditional on the conjugated volume identity and unit orbit patch. The
rank and nilpotence conclusions concern the indicated representatives.
