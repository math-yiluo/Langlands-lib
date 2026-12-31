# Inserting packet tests at the selected finite places

`OutsideAdmissibleStatement` is a test-space lemma for the products used in
Arthur, §7.4, (7.4.7)–(7.4.16), and Mok, §8.4, (8.4.1)–(8.4.10). The precise
formulation comes from the Library's `HeckeData.space` and the adelic
coordinates of `OutsideSplittingStatement`.

Fix a family of distinct finite places, the local group isomorphisms onto
the identity subgroups and coordinates with the corresponding local
projections and complementary projection. Assume that the twisting map is
the identity and the designated central subgroup has trivial projection to
every selected place.

A `ComplementaryTest` has compact support on the complementary group. Its
pullback by `dropFiniteFactors` must be adelically smooth, transform under
the prescribed inverse central character and satisfy a Hecke bound. Compact
support of this pullback on the full adelic group is not required.

For each such test and any tuple of local identity tests, the product in
these coordinates belongs to the global Hecke space. The finite level can
shrink with the tuple. The result concerns admissibility and makes no
assertion about matching distributions.
