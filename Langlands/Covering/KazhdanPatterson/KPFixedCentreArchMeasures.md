# Finite changes of central Haar measures

`CentreRescaling p q z` records a choice of positive factors $a_w$ such that
$q_w=a_w p_w$, with $a_w=1$ off a finite set, and $z=\prod_w a_w$ in
$\mathbb C$. The local groups can vary with $w$. This definition isolates the
change of normalization in `KPTraceCoverData.RealizesRestrictedTensor`.

For Hausdorff, locally compact, second countable topological groups, their
closed centres inherit these properties. For Borel Haar measures agreeing
outside a finite set, `exists_centreRescaling` uses the Haar scalar factor on
each centre. Equal measures give scalar one. The product is nonzero and
`CentreRescaling.product` shows that it multiplies the product of local
central averages whenever the original averages are almost everywhere one
in the cofinite sense. The proof scales each integral, then distributes the
finite product using finite multiplicative support for both families.

`KPTraceCoverData.RealizesRestrictedTensor.rescale` leaves the global measures,
characters, ordinary local measures and ordinary denominator intact. Replacing
the covering denominator $t$ by $t/z$ multiplies the split test by $z$, by
linearity of the integral. This preserves continuity, compact support and the
inverse coefficient law. The global central average scales by the same factor.
For a restricted tuple, almost all entries belong to the lifted level at tame
places and have integral unit determinant. The old factorization and
`kpTraceTailUnit_on_level` give the required value one there, so the product
identity applies. Almost all local normalizations persist because the two
families of measures agree there.

Over a totally complex number field, `KPTraceCoverData.exists_archRestrictedTensor`
combines this calculation with `exists_realizesRestrictedTensor` and
`KPArchRadial.exists_archCentreMeasures`. The latter changes only the finitely
many infinite measures on the cover. The resulting measures satisfy the
power-coordinate condition `HasArchCentreMeasures` and give a single pair of
nonzero denominators for every compatible pair of characters whose ordinary
character is trivial on the positive real split factor.
