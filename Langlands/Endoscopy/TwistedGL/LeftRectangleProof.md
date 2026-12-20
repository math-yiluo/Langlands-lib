# The left rectangle on pinned induced sections

`Langlands.Endoscopy.TwistedGL.leftRectangle` proves
[`LeftRectangleStatement`](LeftRectangleStatement.md). The two squares are
those on the left of the enhanced diagram in Atobe, Gan, Ichino, Kaletha,
Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of
classical groups*, arXiv:2410.13504v3, proof of Theorem 3.4.2, pp. 71–72
(`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
Here the bottom induction uses the images of the row reversals. The
permutation \(r\) corresponding to \(w_2\) can be any reordering for which
the given normalized value exists.

The proof shows that both arrows of the second column are pinned transports
of arrows of the first column. The upper arrow is the transport of the
reordering value \(A\). The lower arrow is the transport of the row quotient
\(q\). Every assertion of `LeftRectangle` then reduces to a property of
`PinnedPullback.transport`, together with uniqueness of normalized values.

## Notation

For pinned pullbacks \(P\) on the source and \(Q\) on the target of an
intertwining map \(M\) between induced representations,
`PinnedPullback.transport P Q M` is \(Q\,M\,P^{-1}\). As in
`LeftRectangle`, \(P_2,P_1,P,P_3\) are pinned pullbacks on the second list,
the first list, the induction of the row images and the full target of the
row embedding \(j\), and \(j_\theta=P_3\,j\,P^{-1}\). Write \(\sigma\) for the
block-diagonal permutation of the row reversals and \(\theta(w)\) for
`thetaWeyl w`.

## Auxiliary results in the module

- `IsNormalizedTo.unique`: two maps with the same source and the same named
  target that are both normalized values for the same permutation are equal.
  Both are the normalized value composed with the identification of targets
  `inducedCast`, and `IsNormalizedValue.unique` identifies the normalized
  values.
- `IsNormalizedTo.unique_comp`: if \(j\) is injective and both \(jq\) and
  \(jq'\) are normalized values for the same permutation, then \(q=q'\). This
  follows from `IsNormalizedTo.unique` applied pointwise and injectivity of
  \(j\).
- Properties of transport. `PinnedPullback.transport_apply` and
  `PinnedPullback.transport_apply_equiv` evaluate a transport, the latter
  on \(P f\) as \(Q(M f)\). `PinnedPullback.transport_injective` and
  `PinnedPullback.transport_surjective` say that transport preserves
  injectivity and surjectivity. `PinnedPullback.transport_comp` says that
  transport respects composition:
  \[
    R\,(M'M)\,P^{-1}=(R\,M'\,Q^{-1})(Q\,M\,P^{-1}).
  \]
  `PinnedPullback.eq_transport` says that a map \(N\) with
  \(N(Pf)=Q(Mf)\) for all \(f\) equals the transport of \(M\).

## The general rectangle

`leftRectangle_of` proves `LeftRectangle` for arbitrary data of the right
shape. The data are a reordering value \(A\) on irreducible admissible
tempered blocks, which `IsNormalizedTo` names as a normalized value for
\(r\), and a surjection \(q\) followed by an injection \(j\) whose composite
is the normalized value for \(\sigma\).

**Upper arrow.** `pinnedValue` (`PinnedValueStatement`) applied to \(A\)
gives a map \(A_\theta^0\) that is the normalized value for \(\theta(r)\)
and satisfies \(A_\theta^0(P_2f)=P_1(Af)\) for every \(f\). Any other upper
arrow equals \(A_\theta^0\) by `IsNormalizedTo.unique`. So the upper arrow
exists uniquely and the first square commutes.

**Lower arrow.** The composite \(jq\) is the normalized value for
\(\sigma\), so it satisfies `IsNormalizedTo` with identity casts.
`pinnedValue` applied to \(jq\) gives the normalized value \(M_\theta\) for \(\theta(\sigma)\) with
\(M_\theta(P_1f)=P_3(jqf)\). Put \(q_\theta^0=P\,q\,P_1^{-1}\). By
`PinnedPullback.eq_transport` and `PinnedPullback.transport_comp`,
\[
  M_\theta=P_3\,(jq)\,P_1^{-1}=j_\theta\,q_\theta^0 ,
\]
so \(q_\theta^0\) is a lower arrow. The map \(j_\theta\) is injective by
`PinnedPullback.transport_injective`, and `IsNormalizedTo.unique_comp`
shows that every lower arrow equals \(q_\theta^0\).

**Remaining assertions.** For any upper arrow and any lower arrow, the
uniqueness just proved replaces them by \(A_\theta^0\) and \(q_\theta^0\).
The lower arrow is surjective by `PinnedPullback.transport_surjective`,
since \(q\) is. The second square \(q_\theta^0(P_1f)=P(qf)\) is
`PinnedPullback.transport_apply_equiv`. The rectangle
\(q_\theta^0(A_\theta^0(P_2f))=P(q(Af))\) follows by rewriting with the two
squares.

## The statement

`leftRectangle` specializes `leftRectangle_of` to the data of
`LeftRectangleStatement`. The flattened family of rows has blocks
\(\delta_{g,j}\), so the hypothesis `TemperedRows` makes every block
irreducible, admissible and tempered. `rowQuotientFactorization`
(`RowQuotientStatement`) at the regular presentation and zero outer shift
says that `rowQuotient` is surjective and `rowEmbedding` injective, and that
their composite is the normalized value for the block-diagonal permutation
of the row reversals. The hypothesis `IsReorderingValue` gives a normalized
value \(R\) for \(r\) on the permuted data with \(A\) equal to
`reorderingMap` applied to \(R\). Together with the identities
`permutedShape_undoSort`, `permutedBlocks_undoSort_heq` and
`permutedParameter_undoSort`, which say that permuting by \(r^{-1}\) and
then by \(r\) returns the original data, this is the form of
`IsNormalizedTo` that `leftRectangle_of` requires.

## The proof via the image factorization

`leftRectangle_via_factorization` proves the same statement using
`leftRectangle_of_factorization`. It starts with `IsReorderingValue` and
identifies the upper arrow directly as a transport.

For pinned pullbacks \(P,Q\) and an intertwiner \(U\) between their source
models, write \(U^\theta=QUP^{-1}\) for `PinnedPullback.transport`. The
identity \(U^\theta(Pf)=Q(Uf)\) follows by cancellation of \(P^{-1}P\).
Every section of the pulled-back source is of the form \(Pf\). Evaluating
there gives `PinnedPullback.transport_comp`, which says that transport
preserves a composition when the same pullback is used on the intermediate
space. Conjugation also preserves injectivity and surjectivity since the
pullbacks are linear equivalences.

`PinnedPullback.transport_equiv` is the evaluation identity with the
underlying linear equivalences of the pullbacks.

For irreducible admissible tempered blocks and an invariant additive
character with the given self-dual measure, [`pinnedValue`](PinnedValueProof.md)
provides a normalized value for the reflected permutation satisfying this
same identity. Equality on all \(Pf\) identifies it with \(U^\theta\).
This proves `IsNormalizedTo.transport`.

`IsNormalizedTo.unique` follows by expressing both maps as normalized
values followed by the prescribed target casts. The values agree by
[`IsNormalizedValue.unique`](../../Representation/NormalizedIntertwining/NormalizedValueUniqueness.md).
The casts agree by proof irrelevance for the equalities of the shape,
blocks and parameter.

`leftRectangle_of_factorization` starts with the reordering value \(A\)
and a normalized value \(jq\) for \(\sigma\), where \(q\) is surjective
and \(j\) injective. Let \(P_2,P_1,P,P_3\) be the pullbacks on the source
of \(A\), its target, the target of \(q\) and the target of \(j\), respectively.

* The target identification in `reorderingMap` cancels \(r^{-1}\) with
  \(r\) on shapes, blocks and parameters. This gives `IsNormalizedTo` for
  \(A\). The source has the same tempered blocks in permuted order. Thus
  \(A_\theta=P_1 A P_2^{-1}\) is normalized for `thetaWeyl r` and is the
  unique upper arrow.
* The target of \(jq\) is already the permuted induction, so the cast is
  the identity. Transport gives the normalized value for `thetaWeyl σ`
  in the form
  \[
     P_3(jq)P_1^{-1}=(P_3 j P^{-1})(P q P_1^{-1})=j_\theta q_\theta.
  \]
  If \(V\) is another lower arrow, uniqueness of the full normalized value
  gives \(j_\theta V=j_\theta q_\theta\). Injectivity of \(j_\theta\)
  gives \(V=q_\theta\) on every section. Surjectivity of \(q\) passes to
  \(q_\theta\).

Replacing arbitrary normalized arrows by these unique transports now gives
\(A_\theta P_2=P_1 A\) and \(q_\theta P_1=Pq\). Applying both identities
in succession gives \(q_\theta A_\theta P_2=PqA\).

Finally `leftRectangle_via_factorization` applies
[`rowQuotientFactorization`](RowQuotientProof.md) to the given regular row
presentations with weakly decreasing exponents and zero outer shift. This
supplies the surjective `rowQuotient`, injective `rowEmbedding` and the
normalized value of their composite for the block diagonal permutation
of the row reversals. The inverse of `flattenBlockEquiv` reads each flat
index as a row and an index within it, giving the block hypotheses from
`TemperedRows`. The composite \(qA\) is `langlandsProjection` by definition.
