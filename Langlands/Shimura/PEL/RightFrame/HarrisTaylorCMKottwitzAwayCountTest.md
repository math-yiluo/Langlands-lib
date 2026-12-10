# Away Hecke coefficients in the split finite test

`HeckeConvolutionAwayHeckeLabelStatement` describes a finite convolution at a
level with components \(L_p\) and \(K^p\). The first input is a linear
combination of double cosets whose labels have trivial \(p\)-component. The
second input is a local Hecke function at \(p\) times the characteristic
function of \(K^p\). The resulting function is the product of the original
away Hecke combination, with its coefficients mapped to \(\mathbf C\), and
the local Hecke function. This is the finite test identification used in the
regular count comparison of `HarrisTaylorCMKottwitzRegularCountTestComparison`.

The proof `heckeConvolution_awayHeckeLabel` uses the product decomposition
`localSplit`. It characterizes membership in the finite adelic level by
membership in both components. On the slice with \(p\)-component \(1\), it
then identifies double coset membership with membership in the corresponding
away double coset. In one direction the proof projects the two multiplying
level elements to their away components. In the other direction it lifts
both away elements with \(p\)-component \(1\).

Evaluation of `levelHeckeCombination` is linear in its terms. Reindexing by
the embedding `awayHeckeLabel` and applying the double coset equivalence to
each characteristic function identifies the restriction `awayHeckeTest`
with the combination formed at \(K^p\). All inserted labels have
\(p\)-component in \(L_p\), so
`levelHeckeCombination_mem_localLevel` supplies the support hypothesis for
`heckeConvolution_splitLocalTest`. Substituting the restriction identity in
that factorization gives the result.
