# The global signed expansion before grouping by endoscopy

Kottwitz, *Stable trace formula: elliptic singular terms* (1986), (9.6.1)–(9.6.5), passes from rational classes to the sum of orbital terms weighted by the sign and obstruction character. `SignedExpansionStatement` performs this step for any family of elliptic presentations with distinct geometric classes in the target. The index set can be infinite.

`EllipticPresentation` collects the data of one such class. It specifies a `SemisimpleDatum`, reductivity of the inverse image centralizer, simple connectedness of the reference derived group, ellipticity, the rational lift duality, a comparison of component groups, and the adelic evaluations and fibre duality laws. No counts, support conditions or obstruction characters are fields of the presentation.

For a family indexed by $z$, write $H_z$ for the reference centralizer, $R_z(c)$ for the diagonal orbital value on a rational class, and $O_z(a)$ for the orbital value on an adelic class. The assertion is that one family of obstruction characters $\omega_{z,a}$ works simultaneously for all the indicated quotient measures, representatives and tests. For continuous compactly supported complex tests and conjugation-compatible measures it gives

$$
\sum_{(z,c)}\tau_1(H_z)R_z(c)
=\tau_1(G)\sum_{(z,\kappa)}\sum_a \omega_{z,a}(\kappa)e_z(a)O_z(a).
$$

Both the obstruction and the centralizer sign product are specified on every representative. Each parameter group is finite. The ordinary adelic values, rational values and signed sums over adelic classes have finite support on the corresponding sets of pairs. The assertion does not identify an indexing family with the full set of noncentral elliptic classes or perform the endoscopic reindexing.
