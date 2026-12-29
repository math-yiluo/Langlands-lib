# Diagonal face coefficients from twisted action counts

`InvariantCut.OrbitExpansion` records, at a given truncation, the following
data for a finite abelian group of twists and a centralizer quotient $C$.

* The scalar $a$ times the projected lattice covolume is $C.\mathrm{factor}$.
* For each twist $l$ there is a `FaceOrbits` table, with $q^n$ lifts per
  compact coset.
* The cardinality of its rational action groupoid is
  $\sum_\psi \psi(l) f(\psi)$ for the specified function $f$.

The scalar is nonzero by `CentralizerQuotient.factor_ne_zero`. When the
half-density $\delta$ satisfies $q^{r+n}\delta=1$, `OrbitExpansion.coeff`
identifies the coefficient of `faceHitTrace` at any $\psi$ with $f(\psi)$ by
`faceHitTrace_of_orbits`.

Consider the retained place and the auxiliary list of a transverse diagonal
model with nonzero lower discriminant representing the given regular
parameter. Write $q=|k|$ and $d=(m/2)\deg(\mathrm{projection})$ for even
section degree $m$.

* On the original row at $N$, let $R$ be the set of all roots and $R_N$
  the set of Levi roots. Assume an expansion for `branchProductLabels` with
  $n=d(|R|-|R_N|)$. Then $r=d|R_N|$ gives $r+n=d|R|$.
  `BranchList.original_normalization` and the residue field cardinality
  formula give the asserted density cancellation. Applied to the coarse
  character of a central twist, this proves `productCoefficient_of_orbits`.
* For an admitted induced node $i$, take the top face of its own row with
  `nodeProducts` and any invariant in the finite twist group. Here the
  expansion is required with $n=0$, so each fibre is a singleton.
  `BranchList.node_normalization` gives the cancellation with $r=d|i|$.
  This proves `nodeCoefficient_of_orbits` for every character, including the
  trivial one and for any choice of the finite root set specifying the face.

These implications use the indicated expansions as hypotheses. The
normalizations come from the diagonal density formulas and do not require a
separate assumption on the measured product.
