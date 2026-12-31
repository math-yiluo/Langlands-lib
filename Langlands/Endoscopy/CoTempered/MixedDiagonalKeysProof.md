# Realizing the diagonal parameters at unchanged ranks

`mixedDiagonalKeys` proves [MixedDiagonalKeysStatement](MixedDiagonalKeys.md).
Starting from the hatted presentation `P.q`, the proof replaces the mixed
residual parameter by its diagonal restriction and retains the GL block.
The resulting residual and ambient parameters are both tempered.

## The residual blocks

Write $m$ for the multiplicity at the lower endpoint of the chain. Case (4c)
gives $m>1$, hence $m=(m-2)+2$ as natural numbers. This supplies the count
needed by [mixedReplacement](MixedReplacementProof.md). Its `Restricted`
conclusion gives the allowed parity of every residual block.

The distinguished block has Deligne and Arthur lengths $(n+1,2)$. Its parity
test uses $(n+1)+2-1=n+2$ modulo two. On the diagonal the lengths become
$(n+2,1)$ and, if $n>0$, $(n,1)$. Both pass the same test. The remaining
blocks are unchanged. This proves `diagValid`. The rule `I.good` gives good
type for the original residual group, and `StandardRange.sign` transports it
along `P.change₀` and `P.group₀` to the residual group of `P.q`.

The identity

$$
(n+2)+n=2(n+1)
$$

preserves the contribution of the distinguished Weil class both to the
weighted degree (`diagDegree`) and to the exponent of its determinant
character (`diagDet`). At $n=0$ the sole new length is two, so the omitted
summand contributes neither dimension nor a determinant factor. The naming
rules `I.dim` and, when `K = none`, `I.det` translate these identities to the
catalog. The distinguished class has positive dimension, so the residual
dimension is positive and the zero-dimensional exception in
[MixedPresentationStatement](MixedPresentation.md) cannot arise.

## The common presentation

Apply the assumed `MixedPresentationStatement` with rank drop zero and the
self-dual block `P.q.gl j` at the unique index of `P.q`. It gives a one-block
presentation with the prescribed residual multiset and empty residual bad
part. For both group indices, `sameRank` uses equality of standard degrees
within the same family to recover the original index. The family retains the
even orthogonal discriminant or the unitary extension where applicable.

By `P.gl'`, `I.gl` and `I.swap`, the retained GL block has the GL length on
the Deligne factor and Arthur length one. Its two copies in the ambient
multiset give exactly `MixedBlocks.extend`, since the chosen dual on Weil
labels is the identity. Only the residual multiset needed the good-type test.
Finally the shape hypothesis and `TensorCatalog.adim` give Arthur dimension
one on every block of each new multiset. The temperedness criterion in
`B.Presents` applies separately to the residual and ambient keys.
