# Comparison with the regular centralizer

`Langlands.Ngo.RegularCentralizerComparisonStatement` states the split case
of Ngô, *Le lemme fondamental pour les algèbres de Lie*, §2.1, printed
pp. 29–30, Lemma 2.1.1 and the construction following it.

Fix a split pinned group over a field satisfying `GoodCharacteristic`,
an action representing the adjoint action, a characteristic map
$\chi \colon \mathfrak g \to \mathfrak c$ and a Kostant section $\epsilon$.
Write $I$ for the stabilizer group scheme on $\mathfrak g$ and
$J=\epsilon^*I$ for `regularCentralizer`. The statement asserts that $J$
and the restriction of $I$ to the regular open are smooth and commutative
over their respective bases.

There is a unique group scheme homomorphism $\chi^*J \to I$ satisfying
`IsSectionExtension`. On the regular open, after the canonical comparison
of iterated pullbacks, the map is an isomorphism. For a regular point $x$
and a transporter taking $\epsilon(\chi(x))$ to $x$, this isomorphism acts
by conjugation by that transporter. The condition is imposed on all
test schemes. Uniqueness concerns extensions with this prescribed behavior.
Every such extension is equivariant on the whole Lie scheme. On a test
scheme the value at $(\operatorname{Ad}(g)x,j)$ is the conjugate by $g$
of the value at $(x,j)$, with the same $j$ over their common invariant.
The statement fixes the section and makes no assertion about constructing it.
