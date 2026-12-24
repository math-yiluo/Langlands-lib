# The ordinary and endoscopic expansions at the identity

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, III.1.4, pp. 318–320, compare two developments as $a$ approaches
the identity in the split component of the Levi. `UnipotentDevelopment`
records the data used in the comparison at a single stable input $\delta$.
The model is an untwisted group with a fixed system $B$. The roots,
weights, and integral rows incorporate this choice. The formulas make
sense for any local rows with the indicated support and expansion properties.

`Z` describes semisimple support $\{1\}$ on the source. The primed
parameter is the value of the stable parameter at the identity, so the
chosen coordinates must realize that parameter as the desired unipotent
fibre. `P` uses the actual Levi transfer on tests. The primed distributions
at $\xi(a)$ must transfer to the central translates of the transfer of
$\delta$ for generic $a$ near one. The scalar expansions of II.3.3 and
II.3.9 use the same intermediate distributions, evaluated in the two
different rows. Their ambient coefficients use `LocalCoefficient.row`,
with logarithmic germs at a common denominator and the ordinary induction
quotient. The ordinary basis weights include the signs in the expansion.

`UnipotentFormula` distinguishes the two conventions of II.3.8. The
identity recursion uses the ordinary quotient even at the identity
summand. The other formula uses the sum of the transferred stable
coefficients. For every class $J$ with a strictly smaller set of roots,
the latter requires the projection data of `EndoscopicRestriction`, the
primed stable comparison of III.1.2(i), equality of the ordinary basis
weights on $J$, and the inductive coefficient identity for the subsystem.
This condition supplies no coefficient identity for a class containing
every root.

`LeviTransfers.unipotentSpan` is the sum of the images of the individual
stable fibres over the identity parameters. It expresses the spanning
condition used at the end of III.1.4 without choosing decompositions of
individual distributions.
