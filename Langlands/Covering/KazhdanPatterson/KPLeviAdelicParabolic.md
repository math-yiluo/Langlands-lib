# Compact factorization for the covered adelic parabolic

`KPTraceCoverData.adelicParabolic B` and `adelicStandardCompact` are the full preimages under the KP projection of the adelic block parabolic and of `PrimitiveAdelicHeight.standardCompact`. The first subgroup is closed by continuity of the projection and the closed block equations. The second is compact by properness of the finite central cover.

`adelicParabolic_iwasawa` gives a surjection from their product onto the cover by multiplication. Apply `exists_isStandardIwasawaFactorization` to the projection of $g$ and choose a lift $k$ of the compact factor. The projection of $g k^{-1}$ is upper triangular and therefore belongs to every standard block parabolic. This proves the factorization without choosing a splitting of the compact subgroup.

`parabolicHilbertCoinduction` uses this factorization in `hilbertCoinduction` for an inducing action satisfying the modular norm law. `twistedParabolicEmbedding` restricts the twisted finite-place inclusion to the corresponding parabolic. Check the lower off-diagonal block equations of the adelic matrix place by place, using the local parabolic at the chosen place and the identity at all other places.
