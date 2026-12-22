# Recovering the splitting presentation from the root maps

For the elliptic multiplication torus in \(\mathrm{SL}_2\), the matrix
hypotheses of `IsSplittingPresentation` can be checked on a simple coroot,
the two root homomorphisms and one value of the \(a\)-data.
`isSplittingPresentation_of_rootMaps` makes this reduction for a given
rational splitting, \(a\)-data, and an isomorphism from the pinned torus
to the preimage torus over the separable closure. The isomorphism must be
conjugation by a point with matrix the ordered eigenbasis \(g\).

## The coroot and the Tits representative

`HasUpperRootMaps` requires that the simple coroot at \(v\) have matrix
\(\operatorname{diag}(v,v^{-1})\). For the positive root it uses the root
homomorphism normalized by the pinning. It also requires an opposite-weight
root homomorphism such that the three-term product normalizes the torus.
At \(1\) and \(-1\), respectively, their matrices must be
\[
  \begin{pmatrix}1&t\\0&1\end{pmatrix},\qquad
  \begin{pmatrix}1&0\\-t^{-1}&1\end{pmatrix}.
\]
The proof computes the product of the first, second and first matrices.
This gives `tits` at scale \(t\). The one-letter expression is reduced
because the reflection sends the simple root to its negative. This proves
the reflection condition in `IsUpperPinning`. The coroot points themselves
give its diagonal condition.

## The torus term

`transportedCorootPoint_conjugate` relates the geometric coroot point in
`QuadraticSplittingProduct` to `pinnedCorootPoint` by the base change
equivalence on points and the given conjugation. Thus a contributing
coroot at \(v\) has matrix \(g\operatorname{diag}(v,v^{-1})g^{-1}\).
By `splittingTorusPart_quadratic` the only possible contribution is from
the chosen simple root, and it occurs precisely when the Galois element
moves \(\tau(\omega)\). Hence the single value \(v=2\tau(\omega)s\) at
the transported root gives `HasSplittingCoordinates`.

Finally `ellipticProjectionIso` upgrades `scProjectionIso` to an
isomorphism of commutative group schemes. Its induced identification of
character lattices transports the \(a\)-data to the preimage torus and
specifies the character at which to check the single value above.

This calculation specializes the simple representatives and splitting
product of Langlands and Shelstad, *On the definition of transfer
factors*, §§2.1–2.3, using `TitsSection`, `PinningCoordinates` and
`SplittingValue`. It assumes the indicated root maps, normalization,
conjugation and rational splitting. It does not construct a pinning.
