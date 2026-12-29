# Paley–Wiener images at a height modulo torsion

Arthur, *A stable trace formula III*, §5, pp. 67–68, describes the
transform image at a fixed height by an equivariance condition. We
derive the analogous statement for heights modulo torsion from a
Paley–Wiener hypothesis on the whole component.

Write \(R_y(f)\) for the evaluation of `fullSourceRow` at distribution
\(\varphi(y)\). `SourcePaleyWiener` says that the transforms of tests
annihilated by all the outside distributions are precisely the
\(W\)-invariants of a subalgebra \(P\) of functions on the parameter
space. Assume the outside span is stable under exponential twists and
that the change of parameter \(u_\ell\) realizes the twist of
\(\varphi(y)\) by \(\exp(i\ell)\).

`SourcePaleyWiener.free_image` identifies the transform image of
`sourceFreeComponent` at \(a\) with the elements of \(P^W\) satisfying
\[
 p(u_\ell y)=\exp(i\ell(a))p(y).
\]
Necessity follows from the twist formula on supported tests. Conversely,
choose a preimage \(f\) in the whole component. Cutting it at \(a\)
preserves the outside vanishing conditions. For each \(y\), expand the
twisted evaluation of \(f\) using its finitely many height cuts and
subtract the single prescribed exponential. Independence of the height
frequencies forces the coefficient at \(a\) of the original expansion
to equal \(R_y(f)\). This is `fullSourceRow_freeCut_of_eigen`, and it
shows that the cut has the prescribed transform.

`sourceRelativeAlgebra` consists of the elements of \(P\) fixed under
every \(u_\ell\). Multiplying a transform in the displayed eigenspace by
a \(W\)-invariant element of this algebra preserves both invariance and
equivariance. The image description then gives a test on the same height
with the product transform (`SourcePaleyWiener.multiply`).
