# Paired trace comparison from generic counts and support

The criterion `TracePair.OpenSpectra` combines the generic Fourier calculation of `LeviSpectra` with the arithmetic comparison of `GoodOpenData` in `Langlands.Ngo.Nonstandard.SupportedProduct`. It uses a finite field $k$, a prime $\ell$ different from its characteristic, an embedding of the algebraic closure of the $\ell$-adic field into $\mathbb C$, a degree parameter $d$, and the Borel measurable structure on the common real space.

## One subsystem at a time

At every eligible node, `FaceTraces.Spectra` asks for an induced product of two measured Levi blocks. Its height differences must be measurable, and its top value must be the ordinary table entry at that node. For each central twist `NodeTraces.SpectraAt` requires generic Fourier equations for the truncated mass and an open perverse comparison of the coarse coefficient with the given fine coefficients and Tate exponents.

`withCounts` fills the coarse entries from the ordinary table at $q=|k|$ while preserving the fine entries, center data and normalization. For each twist, `GenericSpectrum.of_open` identifies the new coarse expression with the sum over the prescribed fine traces. Indeed, the open comparison forces a constant coarse coefficient almost everywhere on the fundamental domain, so averaging recovers the product value. This proves `Spectra.decomposition`.

## Comparing the two systems

At the original root set of each intermediate Levi, `WeilTrace.SupportedPair` requires the two fine entries to be traces of two complexes at the same degree-one point of a common base. The `GoodOpenData` include supported lifts of the perverse gradings, lisse restrictions on a smooth irreducible affine open, and the transverse comparison there. `GoodOpenData.comparison` yields agreement up to arithmetic semisimplification in every perverse degree. The arithmetic trace theorem gives equality of the two entries, even when the evaluation point is outside that open.

`OpenSpectra.matches_of_compatible` combines these calculations. The ordinary counts hold by construction for the revised coarse entries. Decomposition holds by the generic calculation on each side, and the supported pair gives equality of the fine traces. The remaining normalization factors are unchanged. Assuming they agree, `TracePair.matches_of_counts` gives matching of the table. The criterion still requires the measured products, the geometric comparisons and normalization compatibility.
