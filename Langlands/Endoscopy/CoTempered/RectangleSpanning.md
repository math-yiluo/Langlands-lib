# From a Jacquet count to spanning quotient maps

Fix a supercuspidal representation \(A\) of \(\mathrm{GL}_r(F)\) and
a word \(x\) of \(m>0\) nonnegative integral exponents. Write
\(\sigma_x=\boxtimes_i \nu^{x_i}A\) for `tensor` and \(I(x)\) for
`product`, its normalized induction to \(\mathrm{GL}_{mr}(F)\). The
parabolics below are the standard parabolic with \(m\) blocks of size
\(r\) and its opposite. Put \(x^*_i=x_{m-1-i}\), with indices starting
at zero.

`spanning_of_upper_count` starts with a surjection \(q:I(x)\to P\).
Suppose the upper normalized Jacquet module of \(P\) has a Jordan–Hölder
count at most one for \(\sigma_{x^*}\). Then \(q\) spans the space of
intertwining maps \(I(x)\to P\). The hypothesis is the kind of count
supplied by `RectangleWords.upper_count` for an ordered product of segment
heads. `spanning_of_quotient` allows the count to be checked on a smooth
representation \(Q\) surjecting onto \(P\), in particular when \(P\)
is an irreducible quotient of the ordered product.

## Reversing the tensor

The construction extends the reindexing in `SegmentJacquetReversal` to
any word. The uniform block shape equals its reverse. The block reversal
on its Levi acts by \(g_i\mapsto g_{m-1-i}\), the inverse reindexing
map for `Fin.revPerm`. Consequently `FiniteTensor.reindexEquiv` gives
`tensorReverseEquiv`, an intertwining equivalence from the pullback of
\(\sigma_x\) along this reversal to \(\sigma_{x^*}\).

Pull back both representations in the upper Jacquet count along the
Levi isomorphism. `oppositeJacquetReverseEquiv` identifies the resulting
Jacquet module with the opposite normalized Jacquet module. Transport
along these two intertwining equivalences preserves the count, proving
`upper_iff_opposite_reverse`. Applying this to \(x^*\) and cancelling two
reversals gives `upper_reverse_iff_opposite` with test tensor \(\sigma_x\)
on the opposite side.

## Second adjointness

The twists of \(A\) are supercuspidal and hence admissible. Admissibility
passes to the external tensor and to its normalized induction by
`FiniteTensor.isAdmissible_external` and
`Parabolic.normalizedInductionAdmissibility`. It passes through \(q\)
using the compact open subgroups supplied by block Iwahori factorization.
Thus `Parabolic.normalizedSecondAdjointness` gives a linear isomorphism
\[
  \operatorname{Hom}_G(I(x),P)
    \simeq \operatorname{Hom}_M(\sigma_x,r_{\bar P_{\rm std}}P).
\]
The tensor is irreducible by `tensor_irreducible` and has scalar
endomorphisms by admissible Schur. For nonzero \(q\),
`RectangleHom.of_adjoint` applies the opposite count to this isomorphism
and makes every map a scalar multiple of \(q\). If \(q=0\), surjectivity
makes every map to the target zero.

Finally a surjection \(Q\to P\) gives a surjection on upper normalized
Jacquet modules by `SegmentFullJacquet.normalizedJacquetMap_surjective`.
The count on the target is bounded by that on the source by
`HeadDetectingCount.exists_count_le_of_surjective`. This proves the
variant with \(Q\) by the first criterion.
