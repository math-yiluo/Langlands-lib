# Comparing the local heights and the volumes

`Langlands.Stabilization.Conventions.localLeviHeight` proves
`LocalLeviHeightStatement`. The conventions and their sources are given in
[The local Levi height in a matching parabolic](LocalLeviHeight.md).

1. Evaluation of a restricted character is evaluation after the point
   map. Conversely, if \(\delta^*\chi-\chi\ne0\), valuation detection
   using `centralSplitTorusCharacter` for the connected reductive \(M\)
   produces \(m\in M(F)\) with nonzero valuation for this difference.
   Equality of the two character values on every \(m\) forces that
   valuation to vanish.
2. `LocalLeviHeight.ordinary` writes the unipotent component \(x\)
   as the image of \(y\in U(F)\) under the given map \(j:U\to P\)
   followed by \(P\to G\). Thus \(j(y)\ell(m)\) is a representative
   in \(P(F)\) of \(x i(m) k\) modulo the compact subgroup, where
   \(\ell\) is the Levi section. The retraction \(r\) sends this product
   to \(r(j(y))m\). Every character of \(M\) pulls back along \(rj\) to
   zero on \(U\), so the first factor contributes zero to every valuation.
3. `LocalLeviHeight.compare` uses the factorization provided by `D`
   in that chamber. On \(m\), `localHeightWeight` identifies the local
   logarithm with \(\log q\) times the negative valuation. Linearity of
   `D.project` gives the vector identity and `D.evaluate` gives the
   character identity. Pullback by the identity fixes every character.
4. `weightHull` converts the weight for the positive orthogonal set to
   the projected hull volume. The vector identity matches its vertices
   with the dilates of `L.vertex` after reindexing. In
   `LocalLeviHeight.dilation`, orthogonal projection commutes with
   scaling, and the bijection gives equality of the ranges defining the
   hulls. Apply `weightTransport` on the relative space with the identity
   linear equivalence, unchanged volume, zero translation and positive
   scalar \(\log q\). This gives the dimension of the relative space in
   the exponent even when the hull has smaller dimension.
