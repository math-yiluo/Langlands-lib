# Rational power orbits on a covered Levi

For a standard block shape $B$ of rank $r$, `adelicLeviPreimage` is the inverse image of the adelic Levi under the global linear projection. `adelicLeviProjection`, `adelicLeviInl` and `leviRationalLift` are respectively its projection, the inclusion of the coefficient group, and the restriction of the rational lift to the product of rational blocks.

`KPLeviClass.eq_of_adelicLeviConj` detects rational Levi conjugacy from a conjugator **in the adelic Levi**. The rational map commutes with assembling the blocks, as checked on each matrix entry. Injectivity of the adelic block embedding then yields conjugacy block by block, so `kp_isConj_rational_iff` applies to each pair of blocks.

Under $r>1$ and the first Mezo assumption, `leviPowerOrbitFamily` gives a family of good orbits on this subgroup for any list of representatives indexed without repetitions of rational Levi power classes. Goodness follows from `goodLevi_iff_pow`. The conjugacy criterion separates projected classes. Projecting a compact subset into the ambient adelic general linear group bounds the possible characteristic polynomials, so `finite_ambientSupport` gives local finiteness.

`interpolate_leviPowerOrbitalIntegrals` realizes arbitrary finitely supported values for these orbits by restricting a smooth anti-genuine test on the whole cover. Each centralizer quotient is equipped with a nonzero measure whose orbital pushforward is finite on compact sets. Closedness of the Levi and continuity of the projection give the required closed embedding upstairs. Restricting the open surjective projection to the preimage gives a quotient map. The result follows from `KPGenuineOrbitFamily.interpolate_restriction`.

This extends the single-block orbital argument to the proper Levi terms that occur when comparing geometric expansions.
