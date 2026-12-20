# Extending the inverse comparison at a single root

Let \(B\to U\) be injective, with the discriminant of a toral point
\(x\) invertible over \(U\). Suppose \(g\in G(B)\) and a parameter
\(c\in U\) with \(d\alpha(x)c=-1\) give a conjugator
\(g x_\alpha(c)\) from the toral vector to the section over \(U\).
`canLift_of_conjugator` proves extension of the inverse for this test.

For a root point over \(B\), `exists_torus` realizes its evaluated
characters as a point \(t\) of the split torus. The normalization of the
comparison gives a torus point over \(U\) describing the given element
of the centralizer by conjugation. `compare` identifies it with the image
of \(t\) by `eval_map` and separation by the characters of a split torus.

The root condition gives \(\alpha(t)-1=d\alpha(x)q\) in \(B\) by
`exists_parameter`. Thus `extend_conjugate` and `extend_conj` express the
ambient group element as the image of
\(g(x_\alpha(q)t)g^{-1}\). `lift_on_tests` applies the stabilizer
extension lemma, using the base changes of the given maps on coordinate
rings. `lift_on_toral` specializes this to the invariant ring and the
toral cover. This yields the required point of the regular centralizer.
