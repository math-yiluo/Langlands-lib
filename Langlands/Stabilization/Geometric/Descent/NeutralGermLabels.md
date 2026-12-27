# Ordinary Jordan labels for a trivial local component group

This construction treats the ordinary Jordan correspondence of Arthur,
*A stable trace formula II. Global descent formulas*, §1, pp. 11–12,
in the case of a trivial local rational component group. It applies to
the full unipotent coordinates, including the nonorbital ones discussed
on pp. 16–17. The normalization of the individual orbital lifts used
below is that of *A stable trace formula I. General expansions*, §1,
(1.4), pp. 18–19.

Fix a Jordan slice over a number field and geometric tests at a finite
set of places containing the infinite places. Assume ordinary
[germ transport](GermTransport.md) $R$ and
`Subsingleton (LocalRationalComponents x)` at the projected semisimple
point $x$. Connected full centralizers at every place in the set suffice
by `subsingleton_localRationalComponents`.

For a matched pair of tests, the rational mean of the descendant test
is the single pullback indexed by the identity component. Its lift lies
in the kernel of the component projection. By [inner invariance](InnerGerms.md)
each unipotent basis form has the same value on this pullback and the
original test. Thus `agrees_of_subsingleton` gives equality of the
transported and original coordinates on all matched pairs. The existence
of an ambient match for every descendant test now gives injectivity of
ordinary transport on unipotent labels.

Assume also `BasisOn` for the ordinary family in a specified ambient
block. This normalizes the transported forms as basis vectors and
requires descent of every form in the family into the span of the
unipotent coordinates. By `BasisOn.range_eq` the two families have equal
range. Identifying both with this range gives `neutralLabels`, a
bijection from the unipotent labels on the descendant component to the
ordinary labels of the slice in this block. Agreement on matching tests
characterizes the bijection by existence of a descendant match for every
ambient test. This uses no separate closure hypothesis on the tests.
When `ConjugationCompatible` is available, `neutralLabels_eq` identifies
the result with [the correspondence on component orbits](JordanLabels.md)
applied to the orbit of the given label.

Finally, suppose the ambient rational orbit has its ordinary label in
this slice and the descendant rational orbit has unipotent label $a$
on the specified component. Take quotient measures $m,n$ with nonzero
lift-to-basis ratios $c,r$, respectively. For $z\in\mathbb C^\times$,
`matchesMeasure_neutral_iff` characterizes the additional comparison
$I_m(f)=z I_n(t)$ for every pair of tests with equal normalized regular
germs. By [the scaled identity](MeasureMatching.md) this is equality of
two basis vectors multiplied by $c$ and $zr$. Linear independence makes
it equivalent to the ambient label being the image of $a$ under
`neutralLabels` and $c=zr$.
