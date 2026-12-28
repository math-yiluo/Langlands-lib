# The equisingular step of the nonstandard weighted comparison

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. II, VII.9.2, p. 924, first pass from regular support to support
over an equisingular semisimple class. The ingredients are the regular
lift of II.2.2, the simplification II.4.5 (2) and compatibility of
diagonal germs with the correspondence as in III.6.6.

`NonstandardEquisingularStatement` is this implication for the stable
weighted forms `Tower.s` of `Endoscopy.Weighted.WeightedForms`, in
fixed measure coordinates. Write \(A,B\) for the two families of stable
orbital integrals. Test transfer \(T:B.Q\to A.Q\) has transpose
\(T^*:D_A\to D_B\). For corresponding semisimple supports with
filters \(L_1,L_2\), the conclusion for every \(\delta\) in
`geometricAt A` at \(L_1\) is that \(T^*\delta\) lies over \(L_2\) and

\[
 s_1(\delta)=c\,s_2(T^*\delta).
\]

The same equality is assumed on regular generators in the matching
locus sufficiently near the first support. In the application \(c\)
is the nonstandard coefficient of III.6.4. This implication works for
any fixed scalar.

`StableGerm` requires a finite-dimensional local test quotient and a
diagonal germ. At each node the ordinary expansions on the auxiliary
lifts, including compatibility with the diagonal germ, must hold, and
the larger Levi germs must vanish. These are the geometric inputs
expressing equisingularity. On the first side the expansions need only
hold along the matching locus. `ClassPair` also requires the matching
rows to be supported near the second class and the matching locus to
detect the first local quotient. The statement does not assert these
inputs for arbitrary filters or construct transfer.
