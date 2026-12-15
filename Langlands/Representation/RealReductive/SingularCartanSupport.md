# Reduction of singular Cartan support to one Cayley step

`HasSimpleCartanExpansions` asks that, at regular points fixing any theta-stable Cartan, the local numerator be a sum of exponentials over the Weyl orbit of the specified infinitesimal character. It uses the same chart and basis conventions as `HasRegularSeedExpansions`, allowing repeated orbit points but only constant coefficients. Subtraction preserves the condition by subtraction of the local coefficients.

`eq_zero_of_one_pair` concerns a conjugation-invariant function on the regular set of a connected group with a compact Cartan. It assumes these expansions, a polynomial Weyl bound and a regular Casimir representative. The compact parameter must take real values on the normalized coroots of the complexified Cartan and annihilate at most one opposite pair. To conclude vanishing everywhere on the regular set it suffices to check the following cases.

* Check the given compact Cartan.
* Check any theta-stable Cartan with a real root triple whose inverse Cayley Cartan is compact and admits a parameter with the specified infinitesimal character vanishing on the inverse Cayley normal.

For `vanishesOnRegularCartan_of_one_pair`, induct on the dimension of the split part. All inverse Cayley neighbors have smaller split part. At a putative nonzero regular point use the Cartan polar decomposition to apply `exists_zero_rate_of_ne_zero`. The reality needed for each Weyl translate follows from `hasRealCorootValuesOnePair_of_character` and the Weyl orbit criterion. For the resulting zero-rate exponent, `compact_inverse_of_zero_rate` gives a compact inverse Cartan. The normal evaluation formula `inverseCayleyWeyl_normal` gives zero there because both parts of the coroot evaluation vanish. This is precisely the second test. Finally, conjugacy of compact Cartans supplies the compact base cases and `exists_finset_regularCartanPart` covers all regular conjugacy classes.
