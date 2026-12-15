# Linear expansion of the covolume terms on active labels

`RegularTripleOrbitalData.crystalFactor` isolates the twisted orbital integral common to the away terms. Its nonvanishing implies `HasHodgeTranslate`, since otherwise the function on the twisted orbit vanishes everywhere.

For sufficiently small level, normalized Haar measures and a finite supported orbit set, `integrable_away_of_finite` deduces integrability of the individual away orbital function when the crystalline factor is nonzero. Indeed, a nonintegrable function is nonzero somewhere. The resulting away conjugator and the Hodge translate give a supported level orbit by `nonempty_tripleConjugators_iff` and `orbitOf`. Its finite orbit set then has strictly positive cardinality. The count in `card_levelOrbits` contradicts this, because the Bochner integral of a nonintegrable function is defined to be zero.

`term_sum_active` expands the covolume summand as the weighted sum over the active labels of `HarrisKottwitzActiveLabels`, assuming finiteness only for the corresponding supported orbit sets, with the same smallness and normalization hypotheses. If the crystalline factor vanishes both sides are zero. Otherwise the preceding argument permits integration of the finite sum term by term. This avoids imposing any integrability hypothesis on the cancelled double cosets.
