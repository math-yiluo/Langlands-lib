# Irreducible heads of decreasing products of tempered GL blocks

`Langlands.Endoscopy.TwistedGL.temperedStandardHead` proves
[`TemperedStandardHeadStatement`](TemperedStandardHead.md). That statement
contains the two irreducible-head assertions used for the standard modules in
Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §3.3,
pp. 68–69. The proof reduces both assertions to the Langlands classification
results already in the Library. The first assertion handles weakly decreasing
exponents and the second handles strictly decreasing exponents.

Throughout, \(F\) is a p-adic field with topological data \(T\), \(D\) is a
block shape of total rank \(N>0\), each \(\pi_i\) is irreducible and tempered,
and \(v\) is a list of real exponents. Write
\(X=\)`T.twistedProductInduced D π v` for the normalized product of the
\(\pi_i|\det|^{v_i}\), and \(Y\) for the same product in reverse order.

## Twisting by the exponent zero

`segmentFactorZeroIso` identifies the twist `T.segmentFactor A 0` with \(A\)
for every smooth representation \(A\) of \(\mathrm{GL}_r(F)\). The proof
rewrites the twisting character `T.determinantPowerCharacter r 0` as the
trivial character with `realPowerCharacter_zero` and then uses `twist_one`.

## Weakly decreasing exponents

`hasIrreducibleHead_twistedProductInduced` proves the first assertion: if
\(v\) is weakly decreasing (`Antitone v`), then \(X\) has an irreducible head.

1. By `temperedBlockExhaustion`, each \(\pi_i\) is isomorphic to a normalized
   product of irreducible unitarizable square-integrable blocks
   \(\sigma_{i,1},\dots,\sigma_{i,k_i}\), on a block shape \(S_i\) of total
   rank `D.size i`. Applying `segmentFactorZeroIso` to each factor rewrites this
   as an isomorphism
   \(\pi_i\cong\) `T.twistedProductInduced (S i) (σ i) 0`, with all inner
   exponents equal to zero.
2. Let \(\delta\) be the flattened family
   `Parabolic.flattenedSmoothFamily F T D S σ` on the flattened shape
   `D.flatten S`. It satisfies
   `QuotientImage.IsUnitarySquareIntegrableBlocks`. Let \(s\) assign to the
   flattened index of \((i,j)\) the complex number \(v_i+0\). Its real part is
   weakly decreasing because the outer index map `BlockShape.flattenOuter` is
   monotone (`BlockShape.flattenOuter_mono`).
3. `QuotientImage.exists_upper_opposite` shows, among other things, that the
   induced representation \(I(\delta,s)\) has an irreducible head.
4. The representation equivalence `yEquiv T D π v` identifies \(X\) with the
   induced representation \(I(\pi,v)\). `refinementSourceEquiv`, built from the
   isomorphisms in step 1 and induction in stages, identifies \(I(\pi,v)\)
   with \(I(\delta,s)\). Transporting the irreducible head along the composed
   equivalence (`IsIrreducibleHead.of_equiv`) gives the irreducible head of
   \(X\).

## Strictly decreasing exponents

`isIrreducibleHead_range_of_strictAnti` proves the second assertion: if \(v\)
is strictly decreasing, then the range of every nonzero intertwining map
\(A:X\to Y\) is the irreducible head of \(X\).

1. The data \((D,\pi,v)\) together with the irreducibility, temperedness and
   strict decrease hypotheses form a `T.TemperedLanglandsDatum` \(t\).
2. `QuotientImage.nonempty_standardModule_iso_upper` identifies \(X\) with the
   standard module of \(t\), which is the normalized upper induction of the
   tensor product of its twisted blocks.
3. `nonempty_reversed_iso` identifies \(Y\) with the normalized product over
   `D.reverse` of the twisted blocks read backwards. The target \(Y\) is
   written with `permutedShape D Fin.revPerm` and `permutedBlocks`, and the
   identification is `QuotientImage.nonempty_productInduced_iso` along the
   identity order isomorphism with identity rank transports.
   `QuotientImage.nonempty_reversedProduct_iso_opposite` then identifies this
   reversed product with the opposite induction of the Levi representation
   of \(t\).
4. Under these identifications, `TemperedOppositeImage.isIrreducible_image`
   states that every nonzero intertwiner from the standard module of \(t\) to
   the opposite induction has irreducible image. Strictly decreasing
   exponents are weakly decreasing, so the previous section gives \(X\) an
   irreducible head. `isIrreducibleHead_range_of_iso` combines these facts and
   shows that the range of \(A\) is the irreducible head of \(X\).

## The statement

`temperedStandardHead` introduces the data of
`TemperedStandardHeadStatement`. It proves the first assertion with
`hasIrreducibleHead_twistedProductInduced` and the second with
`isIrreducibleHead_range_of_strictAnti`.
