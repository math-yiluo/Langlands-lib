# Unweighted continuation from a weighted extension

`exists_dense_cExtensionAt` derives unweighted continuations at a dense open set
of unitary unramified characters from a `WeightedCExtension` and nonvanishing of
the upper rational Plancherel density. It uses the weight relation of Waldspurger
2003, Corollary V.2.3, with the nonempty interior of the weighted convergence
domain supplied by that extension.

`weightedCScalarPresentation` presents the scalar weight as \(a/b\) and
identifies the weighted domain with \(D \cap \{b \ne 0\}\), where \(D\) is
the convergence domain of the unweighted family. If \(N/d\) is the given
weighted extension, the numerator and denominator of the unweighted extension
are \(b^2N\) and \(bad\). At any point of the interior of \(D\) with \(b\ne0\),
openness of the nonzero locus of \(b\) gives a point of the weighted interior.
There the weighted clearing identity and the weight relation prove the
unweighted clearing identity. At a zero of \(b\), both products vanish. The
unweighted interior is nonempty by inclusion of the weighted interior.

The nonempty weighted interior implies \(b\ne0\) as a regular function.
The upper density has a reduced fraction with nonzero numerator, transported
to the literal standard Levi along `standardLeviParameterIso` and
`leviRationalPointHomeomorph`. Its numerator takes a nonzero value in the
weighted interior by `rationalUnramifiedRegular_dense_nonzero`. The upper
density is regular there, and the lower density is regular and nonzero there
by definition of the weighted domain. Consequently \(a\) has a nonzero value
there. `ActualCommonLeviV3.dense_rationalUnitaryRegularRestriction_ne_zero`
gives dense open unitary nonzero loci for \(a\) and \(b\) via the character
homeomorphism. On their intersection the denominator \(bad\) is nonzero
because \(d\) is nonzero on the entire unitary torus.
