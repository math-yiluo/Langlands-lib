# Realization of a transferred trace by a semi-finite representation

`AdelicTransferRealizationStatement` is an induction step for the lemma of
Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
volume II, X.5.7, p. 1216. For a stable semi-finite source representation
$a$, the coefficients `R.total` of `AdelicTransferRows` give a semi-finite
representation on the original twisted space. Its trace equals the ordered
transfer of X.5.7 (1) on every adelic test.

More precisely, at every match $f,g$ at an admissible level $V$, the trace
at $\nu$ equals the sum of source traces at $\nu'$ in the fibre of `R.dest`
over $\nu$. After projection to $c^V$ it equals

$$
\sum_{\nu'\,\in\,\mathrm{dest}^{-1}(\nu)}
\sum_{c'^V\mapsto c^V}
\operatorname{tr} \pi'_{\nu'}(c'^V)(g).
$$

The outside relation is `SphericalTransfer` at every place outside $V$.
The infinitesimal map agrees with the central restriction on active rows
by the label hypothesis. The inner sum precedes the outer sum.

The endoscopic inputs are explicit. `TransferTests` supplies the matching
and comparison of adelic and orbital tests. `TransferRows.Controls` and
`Coherent` specify local type and parameter bounds, label compatibility and
compatibility with added spherical units. One assumes the local spectral
transfer trace identity on each **individual** source part at matching
tests. The theorem does not require the trace identity for an infinite
sum of parts or a common ramification bound on the source combination.
It does not construct the local spectral transfer or prove the fundamental
lemma. These belong to the endoscopy theory used in X.5.6–X.5.7.
