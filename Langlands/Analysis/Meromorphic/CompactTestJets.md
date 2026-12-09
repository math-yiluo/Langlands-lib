# Banach spaces of finite jets of compactly supported tests

`compactTestJetSpace` is the range of the first `n + 1` derivative coordinates
of a `C^n` function supported in a fixed compact set. The coordinates live in a
finite product of bounded continuous function spaces with their supremum
norms. Differentiation uses real scalars, and the coordinate maps are complex
linear in the test function.

`isClosed_compactTestJetSpace` adapts the uniform-limit argument of
`CompactTestCompleteness` to a finite number of derivatives. If a sequence of
jets converges, the uniform limit of each derivative coordinate differentiates
to the next through order `n`. The zeroth coordinate therefore gives a `C^n`
function with those derivatives. Its point values outside the prescribed
support are zero by convergence of the original tests. The closed range is
complete when the target of the tests is complete.

`compactTestJetEval` is continuous linear evaluation of the underlying
function. The separation lemma follows because all derivative coordinates of
a jet are determined by that function. This supplies point evaluations as a
separating family on a Banach space whose norm also controls derivatives.
