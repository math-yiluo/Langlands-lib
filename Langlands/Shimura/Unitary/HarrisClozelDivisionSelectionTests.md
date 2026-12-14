# A pair of tests on the finite place group

Write $G$ for the points of the group of units of $A$ at a finite place
$p$ of $F$. For a Haar measure $m$ on $G$ and an admissible representation
$\tau$, `DivisionSelectionTests` specifies two Schwartz–Bruhat functions
$b_0,b_1$ on $G$ with the following properties.

* The character of $\tau$ at $b_0 *_m b_1$ is nonzero.
* For any Haar measure $\nu$, each irreducible admissible representation
  of $G$ on which $b_0$ acts nontrivially with respect to $\nu$ has a
  supercuspidal partner on $\mathrm{GL}_{r+1}(F_p)$ in the sense of
  `IsDivisionLocalTransfer`.

`divisionSelectionTests_nonempty` constructs such a pair when $\tau$ itself
has such a partner. For any pair satisfying these conditions,
`DivisionSelectionTests.twistedDistribution_ne_zero` gives a nonzero trace
on two copies of $\tau$ tensored together, twisted by the exchange of
factors and tested against the external product for $m\times m$.

## Origin and proof

Use the division algebra chart from the local transfer to pull
`divisionSelector` back to $G$. Integrated action against the pullback
is integrated action in the chart with the pushed-forward measure, by
change of variables in the algebraic integral. This identifies finite-rank
operators and hence their traces. It also allows the selection argument
to use any Haar measure, since Haar measures on the division group are
right invariant. Transport irreducibility and admissibility to the chart,
apply `divisionSelector_supercuspidal`, and use the same chart to witness
local transfer for the resulting pair.

For the second test take the normalized indicator of a compact open
subgroup fixing the first test by right translation. Convolution then
returns the first test, which has nonzero trace by
`divisionSelector_distribution_ne_zero`. Finally `cyclicExternalTensorTrace`
identifies the exchange trace with this convolution trace.
