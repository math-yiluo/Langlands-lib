# Projection of the ordinary unipotent series

`UnipotentSeries D B` relates the unipotent indexing in J. Arthur,
*A measure on the unipotent variety*, Theorem 8.1, p. 1269 and the number
field extension on p. 1273, to the central projection in *A stable trace
formula I. General expansions*, §2, pp. 26–30, (2.4) and (2.6).

Use a bijection from $B$ to the local conjugacy classes of rational
unipotent elements at $S$, tagged by the rational component. Choose a
rational lift with semisimple part $1$ and a quotient measure realizing
an orbital ratio for each class. `ofRatios` makes this selection from
`UnipotentLabelEquivalenceStatement` and existence of the indicated
measures and ratios. The coefficient `a b` is the value of the given
`RawInvariant` at that representative and measure. For finite $B$,
`independent` uses `UnipotentInterpolationStatement` and injectivity of
the tags to deduce linear independence of a family matching all the
orbital measures simultaneously on tests.

`FromInvariant` specifies a central extension whose kernel is the
central torus, levels hyperspecial outside $S$ containing the integral
levels almost everywhere, all infinite places in $S$, and finiteness of
the rationally represented labels at each single finite place outside
$S$. It requires `RawInvariant.Projection` at admissible elliptic
unipotent labels. In particular the projection must hold for every
choice of representatives with the given raw values.

With these inputs, finite $B$ and `C.EllipticInputs`, `projectsAt` proves
for every unipotent $e$ that
$$
  C.a_{\rm ell}(e)=\sum_{b\in B} a(b)\,P.\mathrm{coord}(e,b).
$$
At an elliptic label, `expansion` takes precisely the fibre of $B$ over
that label. The label equivalence and `UnipotentCentralProjectionStatement`
give coverage and uniqueness for simultaneous rational equivalence.
`UnipotentIntegralProjectionStatement` ensures that all the representatives
meet the levels. By `UnipotentClassStatement` the label is admissible
and the weight is one. Matching tags in a row force equality of indices,
so the two measures coincide and the comparison scalar is one. The
stabilizer has order one by the central projection statement. This
verifies `FromUnipotent` and allows the integral projection statement
to be applied to this particular expansion. At a nonelliptic label,
support kills the left side and every lift has elliptic label, so all
coordinates vanish. The cited Lean statements are hypotheses of the
corresponding deductions.
