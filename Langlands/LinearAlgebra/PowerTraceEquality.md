# Recovering weighted power traces from large exponents

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS
111 (2010), Proposition 8.1.13, the extension formula after its proof and
Corollary 8.1.14, pp. 140–141 (`ngo-2010-fundamental-lemma-published`,
SHA-256 `63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`),
compares two normalized counts over all sufficiently large finite
extensions to deduce equality over the ground field. The extension
formula expresses each count over the extension of degree `n` as an
alternating sum of traces of the `n`th powers of Frobenius on compactly
supported cohomology in the chosen character summand.

`Langlands.LinearAlgebra.powerTraceSum c F n` is the sum over a finite
index type of `c i` times the trace of the `n`th power of the linear
automorphism `F i`. The intended indices are the finitely many relevant
cohomological degrees, with coefficients given by their alternating signs.
`Langlands.LinearAlgebra.PowerTraceEqualityStatement` states the linear
algebra implication for any two such sums of finite-dimensional spaces
over one field. The indexing types, spaces, coefficients and operators
can differ. If the sums agree at every natural exponent at least `N`,
they agree at every natural exponent, including zero and one.

This generality comes from finite-dimensionality and invertibility.
In the product of the two families of endomorphism spaces, multiplication
by the tuple of automorphisms advances the tuple of powers by one step.
It preserves the span of the tuples with exponents at least `N` and is
injective there, hence surjective there. This puts every earlier tuple in
the same span. The difference of the sums is obtained by applying a linear
functional, so vanishing on the generating tuples suffices. This argument
needs neither semisimplicity nor a splitting field. The module states the
implication and leaves the identification of point counts with power
traces to the geometric setting.
