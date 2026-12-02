# Ordered assembly of segment products over local fields

The module
`Langlands.AllFieldBZ.Representation.Classification.SegmentProductOrderedAssembly`
works over a nonarchimedean local field package `F` with topological data
`T`, in the namespace
`Langlands.AllFieldBZ.Classification.SegmentProductOrderedAssembly`. It
builds segment product data (`SegmentProductDatum`) one entry at a time and
compares their normalized inductions with binary normalized products. It
uses no derivative, no additive character and no classification result.

A datum `d : SegmentProductDatum T n` is a finite ordered family of
segments with one smooth block for each segment, of the degree of that
segment, the degrees adding up to \(n\). Its representation `d.induced` is
the normalized product induction of the blocks along the block shape of the
degrees. Write \(A\times B\) for the binary normalized product
`T.binaryNormalizedProductFunctor a b`. All isomorphisms are isomorphisms
in the category `SmoothRep` of smooth representations, and block carriers
lie in the universe `max uF uV`, as in `SegmentProductDatum`.

## Removing a line of rank zero

- `nonempty_iso_omit_left_line`: if \(A\) is a smooth representation of
  \(\mathrm{GL}_0(F)\) of complex dimension one and \(B\) is a smooth
  representation of \(\mathrm{GL}_b(F)\), then \(A\times B\) is isomorphic
  to \(B\) transported from rank \(b\) to rank \(0+b\) by
  `generalLinearRankCast`.
- `nonempty_iso_omit_right_line`: if \(B\) is a smooth representation of
  \(\mathrm{GL}_0(F)\) of dimension one, then \(A\times B\cong A\) for
  every smooth representation \(A\) of \(\mathrm{GL}_a(F)\). Here the rank
  \(a+0\) is \(a\) by definition, so no transport appears.

Proof. `binaryLeftZeroTensorEquiv` identifies the representation
\(A\times B\), for left rank zero, with the tensor product
\(A\otimes B\) on which \(\mathrm{GL}_{0+b}(F)\) acts through \(B\) after
reindexing matrices (`rankZeroLeft`). A linear equivalence
\(A\simeq\mathbb C\), which exists by
`Module.nonempty_linearEquiv_of_finrank_eq_one`, and the left unit
isomorphism \(\mathbb C\otimes B\simeq B\) of the tensor product give an
equivalence of \(A\otimes B\) with \(B\) that commutes with the action
through the second factor (private definition `secondFactorLineEquiv`).
The private definition `rankCastSymmEquiv` identifies \(B\) pulled back
along matrix reindexing with its rank transport: after substituting the
rank equality, the reindexing is the identity
(`GeneralLinear.reindex_finCongr_rfl`). The right-hand case is the same
with `binaryRightZeroTensorEquiv` and
`Langlands.Derivative.OrderedCuspidalProductNondegeneracy.firstFactorLineEquiv`.

## Operations on data

- `rankCast h d`, for `h : a = b`, is the datum `d` regarded in ambient
  rank \(b\). The segments and blocks are unchanged
  (`rankCast_segments`), so the property `HasSegmentSocles` is unchanged
  (`rankCast_hasSegmentSocles`), and `rankCast_induced` is the equality
  `(rankCast h d).induced = (generalLinearRankCast T h).obj d.induced`,
  proved by substituting `h`.
- `finrank_zeroDatum`: the induced representation of a datum of total
  degree \(0\) has dimension one. This is the linear equivalence
  `SegmentProductRankZero.zeroDatumLineEquiv` with \(\mathbb C\).
- `cons Δ A d` prepends a segment \(\Delta\) and a smooth block \(A\) of
  degree \(\deg\Delta\) to a datum \(d\) of degree \(n\). It is a datum of
  degree \(\deg\Delta+n\) with one more entry; its segments are
  `Fin.cons Δ d.segments` and its blocks are `Fin.cases A d.blocks`.
  `cons_segments` is the list identity
  `List.ofFn (cons Δ A d).segments = Δ :: List.ofFn d.segments`, and
  `cons_hasSegmentSocles` says that `cons Δ A d` has segment socles if
  \(A\) is an actual socle of \(\Delta\) and \(d\) has segment socles.
  Nothing is assumed about the order or linkage of the segments, and equal
  segments may repeat.
- `datum_cons`: a datum whose segments are indexed by `Fin (q + 1)`, in
  ambient rank \(\deg\Delta_0+\sum_{i}\deg\Delta_{i+1}\), is equal to the
  `cons` of its first segment and first block with the datum of the
  remaining entries. The proof splits the segment family and the block
  family with `Fin.consCases`; the two data are then equal by definition.
- `singletonIso d h i`: if `h : d.length = 1`, then `d.induced` is
  isomorphic to the block `d.blocks i`, transported along the equality of
  its degree with \(n\) (`BlockShape.singleBlock_size`). It composes
  `singleBlockNormalizedProductEquiv`, the evaluation of a normalized
  product over a one-block shape, with the private `rankCastEquiv`, which
  identifies pullback along inverse matrix reindexing with the rank
  transport.

## Prepending a block is a binary product

`nonempty_cons_iso_binary`: for every segment \(\Delta\), every smooth
representation \(A\) of \(\mathrm{GL}_{\deg\Delta}(F)\) and every datum
\(d\) of degree \(n\),
\[
  (\texttt{cons}\ \Delta\ A\ d).\mathrm{induced}\;\cong\;A\times d.\mathrm{induced}.
\]
The statement is `Nonempty` of an isomorphism, and it includes the datum
with no entries.

- If \(d\) has no entries, then \(n=0\). The datum `cons Δ A d` has one
  entry, so `singletonIso` identifies its induced representation with
  \(A\). The representation `d.induced` is a line by `finrank_zeroDatum`,
  so `nonempty_iso_omit_right_line` gives
  \(A\times d.\mathrm{induced}\cong A\).
- If \(d\) has \(r+1\) entries, the block shape of `cons Δ A d` has
  \(r+2\) blocks.
  `OrderedCuspidalProductNondegeneracy.headTailBridge`, which is
  normalized induction in stages for the first block and the remaining
  blocks (`headTailProductInductionIso`), identifies the induced
  representation with the binary product of the universe lift
  `SmoothRep.universeLift` of the first block \(A\) and the normalized
  product of the remaining blocks, which is `d.induced`. The lift is to
  the universe `max uF uV` in which the carrier of \(A\) already lies, and
  `SmoothRep.universeLiftEquiv` identifies it with \(A\); the binary
  product functor carries this isomorphism to the required one.

## Source

These are the conventions for products in Zelevinsky (1980). Transitivity
of induction is §1.1(c), printed p. 170, which restates Proposition 2.3 of
Bernstein–Zelevinsky (1977). It gives the associativity
\((\rho_1\times\rho_2)\times\rho_3=\rho_1\times(\rho_2\times\rho_3)\) of
§1.7(a), printed p. 173, and the product of several factors of §1.8,
printed p. 174. The product over the empty family is the identity
representation of \(G_0=\{e\}\) (§6.5, printed p. 189). The Lean proof
uses induction in stages through `headTailProductInductionIso`. The
statements of this module are the forms of these facts needed to prepend
one factor to an ordered product.

- `zelevinsky-1980-induced-ii`, SHA-256
  `663c79f2ee236626385d242d83107410c1a3291ba5584d4b8abee9cf8af428ac`
- `bernstein-zelevinsky-1977-induced-i`, SHA-256
  `8424600228ab72c5937e45edceefcae410a2a0b8f5ebf282185691542aa89092`
