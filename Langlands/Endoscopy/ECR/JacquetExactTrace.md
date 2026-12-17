# Exactness of the symmetric Jacquet trace

For a short exact sequence of finite-length smooth representations of
$\mathrm{GL}_{d+m+d}(E)$ whose maps commute with the three twisting
involutions, `SymmetricBlocks.jacquetTrace_shortExact` identifies the twisted
trace distribution of the normalized Jacquet module of the middle term with
the sum of the corresponding distributions of the outer terms. All three use
the same Haar measure on the product Levi. The middle block may have size zero.

This is a derived step in passing from the twisted Jacquet functor of
Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3, Appendix C.2,
to finite character combinations in C.3. In `jacquetMap` the Levi action is
pulled back to the symmetric coordinates. This leaves the linear map on
coinvariants unchanged, so `normalizedJacquetMap_exact` gives exactness in
these coordinates. To prove `jacquetMap_comm`, lift each vector to a
representative in the original representation and apply the quotient map to
the given intertwining identity. Admissibility of the three Jacquet modules
then permits `twistedDistribution_shortExact` on the Levi. The argument
requires no equivariant splitting and does not assume semisimplicity.
