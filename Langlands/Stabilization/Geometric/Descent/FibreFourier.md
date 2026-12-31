# Fourier projection on the rational classes in an adelic class

Let \(x\in G(F)\) have full centralizer represented by \(i:I\to G\),
with \(I,G\) connected reductive over the number field \(F\). Write
\(R\) for `AdelicallyConjugateClasses` of \(x\), \(f\) for the induced
dual-centre map, and \(C\) for `Obstruction` of \(f\), the cokernel on
localization kernels. `NaturalFibre.pairing` identifies \(R\) with the
complex characters of \(C\). It composes the transporter equivalence
with the relative pairing obtained from `HasseCharacters.naturality`.
The hypotheses on the groups supply the required smoothness, geometric
connectedness and finiteness properties. There is no condition on
simple connectedness of the derived group.

For a locally trivial cocycle \(a\) of the descendant centre, let
\(o(a)\in C\) be `obstruction`, its cohomology class modulo the ambient
image. Every obstruction occurs, by surjectivity of the quotient map and
of the map from cocycles to cohomology. `obstruction_eq_iff` says that
\(o(a)=o(d)\) precisely when \(a-d\) admits a lift in the sense of
`Parameter.lifts`. This follows from additivity and `obstruction_zero_iff`.

## Projection and the elliptic factor

Write \(\chi_c\) for the character attached to \(c\in R\). Suppose that
\(t\) has finite support on a parameter set \(Y\), and that the summands
satisfy the relative phase law
\[
 v(c,y)=\chi_c(o(a_y))\,t(y).
\]
For each \(b\in C\), `project` proves
\[
 \sum_{c\in R}\chi_c(-b)\sum_y v(c,y)
 = |R|\sum_{y:\,o(a_y)=b}t(y).
\]
All rows are supported on the support of \(t\). Interchange the finite
sums and apply character orthogonality to \(o(a_y)-b\), using
`class_count` to identify \(|C|\) with \(|R|\). `project_difference`
specializes the identity to \(b=o(d)\).

With an `EllipticPresentation` of \(x\), `multiplicity` combines the
count with `EllipticPresentation.order` to identify \(|R|\) with the
product of the Tamagawa factor of \(G\), the inverse factor of \(I\),
and the order of `twists` of \(f\). Taking \(b=0\) gives `expand`,
the passage from the restricted liftable sum with this factor to the
unrestricted sum over rational classes. This extends the calculation
in `ParameterAverage` and `ParameterTorus`. The relative phase law for
the chosen pairing remains an explicit hypothesis.
