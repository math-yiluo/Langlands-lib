# The genus of a reduced scalar extension of a curve

Let a proper curve over the finite extension \(\kappa/k\) be viewed as a
curve over \(k\). Its extension to \(L\) identifies with the pullback over
\(\kappa\) along \(\operatorname{Spec}(L\otimes_k\kappa)\). Replacing the scalar
algebra by its reduction gives a surjective closed immersion into the
base-changed curve. The reduction of that curve factors through the immersion
by the factorization criterion for maps from reduced schemes.

`arithmeticGenus_reduction_fieldExtension_le_finrank` applies the first
cohomology inequality for a closed subscheme of a proper scheme of dimension at
most one. Flat cohomology base change computes the upper bound as the genus over
\(\kappa\) multiplied by the dimension of the reduced scalar algebra over \(L\).
This supplies the scalar-dimension comparison used in
[Stacks Project, Semistable Reduction, Lemma 11.10](https://stacks.math.columbia.edu/tag/0CEE).
