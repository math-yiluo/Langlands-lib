# Conjugation on the lines of unipotent distributions

Arthur, *A stable trace formula II. Global descent formulas*, §1,
pp. 11–16, uses orbits of the component group on the unipotent basis
of the connected centralizer. `conjugateLines_iff` gives a criterion
for choosing the normalization of the vectors on those lines. It is
derived from the ordinary germ and component mean construction. The
regular normalizations of *A stable trace formula I. General expansions*,
§1, (1.4) and (1.6), remain fixed.

Fix ordinary germ transport \(R\), and write \(E_i\) for the full
unipotent coordinates of the descendant on the tuple \(k\). Let \(v_i\)
be the ambient distribution `R.ordinary i`. The following three
conditions together are equivalent to existence of a rescaling for
which the descendant basis is `ConjugationCompatible`.

1. The tests admit pullbacks by all lifts of local components.
2. For each lift \(g\) and index \(i\), there are an index \(b\) and
   \(z\in\mathbb C^\times\) such that \(E_i(t)=zE_b(f)\) whenever
   \(t\) is a pullback of \(f\) by \(g\).
3. Each \(v_i\) is nonzero.

The allowed rescalings are one off the unipotent coordinates at \(k\)
and on every regular orbital label. There is no finiteness hypothesis
on the set of unipotent distributions.

For the forward implication, `transport_scalar` proves \(v_i=zv_b\).
Evaluate on a descendant component mean matching the ambient test.
Pulling back the summand at \(c\) by \(g\) gives the summand at
\(c\bar g\) up to a lift in the kernel. The germ detects the
unipotent coordinate, so inner conjugation leaves its value unchanged.
Right multiplication permutes the finite set of components.

Choose one nonzero vector on each line spanned by a \(v_i\), and
write it as \(w_i v_i\). The scalar equality forces \(w_b=w_i z\).
All \(w_i\) may be divided by the same unit to fix the unique regular
unipotent orbital label if one exists. These scalars turn the relations
on the \(E_i\) into equalities. Inner invariance follows from the
unchanged regular germ.

Conversely, undoing the rescaling gives the test relations with the
ratio of the two scales. The normalized transports are nonzero by
independence of the unipotent coordinates and the component average
formula. `rescaleDescendant_apply` gives nonvanishing before rescaling.
