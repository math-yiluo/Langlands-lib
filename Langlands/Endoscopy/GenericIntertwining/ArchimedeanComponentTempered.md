# Tempered coefficients under restriction to the special subgroup

For the tempered inducing data in AGIKMS (arXiv:2410.13504v3,
§§1.2–1.3, §1.7, Appendix A.6), consider a unitary Hilbert representation
of a two-component group. The subgroup means the whole group of points of
the special part. It has a real reductive realization $R$. This module
derives a coefficient criterion for using the subgroup's tempered results.

Take a measure $\mu$ on ${}^0H$, the zero group of $R$, normally a Haar
measure. `coefficientMeasure` adds its pushforwards to the two charts
$h\mapsto i(h)$ and $h\mapsto\varepsilon i(h)$. `Tempered` requires
unitarity and $L^p$ bounds for all $p>2$ for coefficients of compact-finite
vectors against this measure. Thus the split directions removed in both
charts are those of the subgroup, even if the other component acts by
inversion on a split direction. No identification with the zero group of
an ambient realization is assumed.

Suppose the compact subgroup contains the reflection and pulls back to
$K_H$. Compact-finiteness is equivalent for the two actions because the
full orbit lies in the sum of the subgroup orbit span and its reflected
image. With Borel structures `Tempered.restrict` bounds the first chart by
the sum and composes with the inclusion. `tempered_of_restrict` proves the
converse for unitary representations of a topological group. The other
chart uses the reflected first vector by unitarity. This proves equivalence
with `RealReductive.IsTempered` on the restriction under these conditions.

`restriction_cases` computes the index of the image and applies the
unitary index-two splitting theorem. `part` realizes each closed irreducible
subspace as a Hilbert representation of the subgroup. Compact-finite
vectors in it remain compact-finite under inclusion, so its coefficients
inherit the same bounds. `Tempered.cases` gives either an irreducible
tempered restriction or two orthogonal irreducible tempered summands,
with the two actual image equations under reflection. In particular no
choice of a reflection-fixed summand is needed.
