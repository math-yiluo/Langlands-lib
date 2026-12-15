# The linear quotient measure in matrix coordinates

`kpTraceLinearQuotientHomeomorph` is the homeomorphism from the rational quotient of the group scheme norm one points of $\mathrm{GL}_{r+1}$ to the left quotient of the determinant norm one adelic matrices by rational matrices. It is induced by `normOneAdelicHomeomorph`. Compatibility with rational points follows by transporting a rational matrix through `rationalEquiv` and using `adelicHomeomorph_rational`.

Push forward the group scheme Haar measure by this group isomorphism and the norm one quotient Haar measure by the quotient homeomorphism. `kpTraceLinearQuotientHomeomorph.compatible` proves the Weil formula with counting measure on the rational matrices. It applies `isCompatible_map_equiv` to `normOneRationalQuotientHaarMeasure_isCompatible` and uses bijectivity on rational points to preserve counting measure.

Composing the inverse quotient homeomorphism with `canonicalNormOneQuotientHomeomorph` identifies the matrix quotient with the canonical split centre quotient. The composite preserves the indicated quotient measures by `measurePreserving_canonicalNormOneQuotientHomeomorph`. Equivariance for positive right translations follows on representatives by multiplicativity.
