# Coverage and convergence of rescaled nonstandard rows

`NonstandardRowsScaleStatement` is a local consequence of the change of
variables used in Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 2, VI.5.7, p. 700. It concerns the measured rows
for the comparison of VI.5.6 (4)–(5), pp. 698–699. The notation `Local.Data`
records the analytic conditions used in constructing the stable quotients.

Fix a place $v$ of a number field, two local pinned groups and ambient Haar
measures on their rational points. Let $T,T'$ be nonstandard triples for
these groups satisfying `Scaled T T' q`, with $q$ rational and nonzero.
Thus the root correspondence is fixed and both rational maps, as well as
the root factors, are multiplied by $q$. Assume that centralizer and orbit
dimensions on the target regular toral classes have constant values $k,d$.

Then `Local.Data` holds for $T$ if and only if it holds for $T'$. It requires
measured rows for all regular toral parameters rationally represented on
both sides, coverage of every regular stable class on either side, and
integrability for every local test on every individual orbit of every row.
In a row the Lie centralizer measures match under the isomorphisms of
centralizers. The subgroup measures agree with them in exponential
coordinates and the orbit measures obey the quotient formula for the fixed
ambient measures.

The assertion transfers these analytic properties. It does not establish
absolute convergence independently. There is no product formula at this
stage and the local multiplier on the target centralizer measure is
$|q|_v^{-k}$. Applied at each place, the forward implication supplies
`Presentation.Rescaling.RowsExist` from the original rows and the regular
dimension hypothesis in the normalization argument.
