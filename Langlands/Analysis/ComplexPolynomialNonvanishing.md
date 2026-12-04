# The complement of a complex polynomial zero locus

`complexAffineLine a b` is the parametrized complex line
\(z \mapsto a + z(b-a)\) in \(\mathbf C^\iota\), taking \(0\) to \(a\)
and \(1\) to \(b\). `polynomialAlongLine p a b` substitutes this line
into a multivariate complex polynomial \(p\), and
`eval_polynomialAlongLine` says that evaluating the result at \(z\) is
evaluating \(p\) at the point of the line with parameter \(z\).

`isPathConnected_polynomialNonvanishing` proves that the set
\(\{a \mid p(a) \ne 0\}\) is path connected when it is nonempty. For two
points of the set, the restriction of \(p\) to the line through them is
a univariate polynomial which is nonzero at the parameters \(0\) and
\(1\). Its roots form a finite set, whose complement in \(\mathbf C\) is
path connected because \(\mathbf C\) has real dimension two. The image
of a path from \(0\) to \(1\) in that complement stays in the
nonvanishing locus.

`dense_polynomialNonvanishing` proves that the same nonempty set is
dense. Take the line from an arbitrary point \(a\) to a point \(b\) with
\(p(b) \ne 0\). The restriction of \(p\) to this line is a nonzero
polynomial, so the parameters outside its finite root set are dense in
\(\mathbf C\), and continuity of the line puts \(a\) in the closure of the
nonvanishing locus.
