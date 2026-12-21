# One normalization for the nonstandard identity

This is a consequence of the compatible-measure convention of Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.12, and the neutral integral subgroup used for Corollary 8.2.10. It gives an equivalent test for [the stable Lie integral identity](MatchedLieIntegrals.md).

Choose a bounded torus model $I$ of a stabilizer $T$. Its neutral integral points $U$ form a compact open subgroup containing the identity. `neutralHaar I` is the Haar measure giving $U$ volume one. `neutralOrbital I d` uses this measure in the stable Lie integral for $d$. For any Haar measure $dt$, the volume $b=dt(U)$ is finite and strictly positive. Haar uniqueness gives $dt=b\,\mathrm{neutralHaar}(I)$. By [inverse scaling](OrbitalScaling.md),

$$ SO_d(dt) = b^{-1}\,\mathrm{neutralOrbital}(I,d). $$

`matchedLieIntegrals_iff_neutral` applies this calculation to a regular pair of cameral parameters for a simultaneous twist in good characteristic. For any choices of bounded models on the two sides, [the neutral volume criterion](TorusVolume.md) shows that the normalized measures match and that any matching pair has the same $b$ on both sides. Thus the single normalized equality is necessary and sufficient for equality for all compatible measures. The argument requires neither a Picard action nor a counting formula. It does not prove the normalized equality itself.
