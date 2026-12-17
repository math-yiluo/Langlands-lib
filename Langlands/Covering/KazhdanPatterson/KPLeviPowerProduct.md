# Localization of a product of determinant-power blocks

`KPTraceCoverData.powerBlockProduct` maps the product of the individual covered idèle-power blocks to the adelic covered Levi. The distinct factors commute by the Weil-symbol part of `kpAdelicBlockCommutation`, so `MonoidHom.noncommPiCoprod` gives a homomorphism with the required single-factor values.

The determinant of `twistedEmbedding` is the one-place idèle inclusion of the local determinant. The proof evaluates both sides at all places. In particular a local $n$th-power determinant gives an idèle $n$th power. The inclusion also sends the local covered Levi into the adelic covered Levi, since the projected matrix vanishes off its diagonal blocks at every place. This defines `twistedLeviEmbedding` on the whole local covered Levi.

For a positive number of blocks of positive sizes, `localPowerTuple` uses the idèle-power block equivalences to insert the individual local power factors. The theorem `twistedLeviEmbedding_powerBlockHom` identifies the following maps on `blockCoverPowerSubgroup`.

* Multiply locally by `ProductDetection.powerBlockHom` using the given Levi comparison cochain, then apply `twistedLeviEmbedding`.
* Write the tuple in `blockCoverPowerCoordinates`, apply `localPowerTuple`, and multiply by `powerBlockProduct`.

Both maps are homomorphisms. After identifying the source with a finite product it suffices to compare each single factor. There `coveredLeviPowerEquiv_projection_mulSingle` computes the local map, and `fullBlockEquiv_twistedEmbedding` gives the comparison because the adelic equivalence restricts to the idèle-power equivalence. This derives the product identity without a condition on the comparison cochain beyond its defining equations.
