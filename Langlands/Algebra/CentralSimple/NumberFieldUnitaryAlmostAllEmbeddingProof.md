# Local embeddings with unitary involutions at almost all places

`Langlands.CentralSimple.numberFieldUnitaryAlmostAllEmbedding.{u}`
proves `NumberFieldUnitaryAlmostAllEmbeddingStatement.{u}`. Let \(F\)
be a number field, \(E/F\) a separable quadratic extension, and \(B\)
a finite-dimensional central simple \(E\)-algebra with an \(F\)-linear
involution \(\tau\) restricting to the nontrivial automorphism of \(E/F\).
The \(F\)-action on \(B\) factors through \(E\). There is a finite set of
places of \(F\) outside which the following holds for every finite field
extension \(P/E\) in the same universe, with its compatible \(F\)-action,
\(\dim_E B=[P:E]^2\), and an \(F\)-linear involution \(\sigma\) restricting
to the same automorphism of \(E\). For the completion \(K=F_v\), there is
an injective \(K\)-algebra map \(K\otimes_F P\to K\otimes_F B\)
preserving the maps from \(E\) and intertwining the two base-changed
involutions.

The exceptional set consists of the archimedean places, the places
below those where \(B\) fails to split, and the complement of the
cofinite condition in `eventually_chartNormCondition`. This choice
precedes the choice of \(P\) and \(\sigma\).

Write \(d=[P:E]\). `UnitaryTraceForm.exists_traceForm` uses a
\(\sigma\)-fixed primitive element \(\theta\) of \(P/E\) and the
weight \(1/f'(\theta)\), where \(f\) is its minimal polynomial over \(E\).
In the power basis of \(\theta\), the weighted trace form gives an
invertible Hermitian matrix whose determinant equals that of the
antidiagonal matrix. The regular representation intertwines \(\sigma\)
with its adjoint. `exists_completed_traceForm` extends this map to
\(K\), using flatness over \(F\) for injectivity and
`ComplexMatrix.tensorAlgEquiv` to obtain matrices over \(K\otimes_F E\).
The extended Gram matrix \(G\) has signed determinant
\((-1)^{\lfloor d/2\rfloor}\det G=1\), with norm witness \(1\).

The proof branches on whether the image of the quadratic parameter
`skewSq` is a square in \(K\). In the square case, `exists_splitChart`
compares the ambient involution and the adjoint for \(G\) through a
common matrix factor and its opposite. In the nonsquare case,
`exists_nonsplitChart` compares them over the actual quadratic completion.
In even degree it uses the cofinite norm condition for the ambient
adjoint and the norm witness for \(G\). In either case the isomorphism
respects the completed center. Composing the extended regular
representation with it gives the stated embedding.

The target is the specialization to scalar extensions of global fields
of Platonov and Rapinchuk, *Algebraic Groups and Number Theory* (1994),
§6.7, Lemma 6.26, printed p. 365 (PDF p. 375), and Kneser, *Lectures on
Galois Cohomology of Classical Groups* (1969), §5.7, Lemma 1, printed
p. 83 (PDF p. 89). The split and nonsplit comparisons follow the
structure of Kneser's proof, printed pp. 86–87 (PDF pp. 92–93).
The use of a global generator allows the signed determinant of the
trace form to be computed before passing to completions.
