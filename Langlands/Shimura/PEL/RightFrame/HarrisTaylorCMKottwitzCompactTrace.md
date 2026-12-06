# Trace class and the geometric sum on the Harris quotient

Let \(H=G_1\times G(\mathbb A_f)\) and let \(\Lambda\) be the image of
the rational group in \(H\). The definition `rationalQuotientMeasure`
chooses a measure on \(\Lambda\backslash H\) compatible with the supplied
two-sided Haar measure on \(H\) and counting measure on the discrete
subgroup \(\Lambda\). The construction uses the quotient integration
theorem for a closed subgroup of a Hausdorff, locally compact, second
countable group.

The theorem `isTraceClass_compactQuotientTest` assumes in addition that
the rational group scheme is connected reductive and that
\(\Lambda\backslash H\) is compact. It applies to any compatible quotient
measure. The finite test is a sum of weighted coset indicators with
finite support in the coset space for the given compact open level.
Each indicator is right invariant under that level. The intersection
of its finitely many conjugates by the support representatives gives
an open subgroup under which the full test is left invariant.

The convolution descent then expresses the test on \(H\) as a finite
sum of convolutions for the supplied Haar measure. The compact quotient
convolution theorem gives a trace-class operator for each summand, and
linearity gives trace class for the original test. Under the same
topological and reductivity hypotheses, `geometricValue_eq_compactQuotientTrace`
identifies its operator trace with the value of the supplied
`GeometricSide` package. This uses the equality of the compact test with
`orbitTest` on each rational conjugacy class and the compact quotient
geometric expansion.

This proves the operator trace form of the geometric expansion used in
Robert E. Kottwitz, *On the \(\lambda\)-adic representations associated to
some simple Shimura varieties*, Inventiones Mathematicae **108** (1992),
§4, printed p. 660, equation (4.1).
