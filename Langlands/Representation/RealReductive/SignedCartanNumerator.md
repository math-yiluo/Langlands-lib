# Nonpositive translated exponents for a regular seed

This is the sign step in the Weyl numerator bound for limits of discrete series. Its mathematical source is Knapp, *Representation Theory of Semisimple Groups* (1986), proofs of Theorems 12.6 and 12.26(a), printed pp. 434–436 and 462. The proof uses fixed real roots and comparison of normal derivatives to carry the signs through a change of Cartan.

`HasRegularSeedExpansions` requires numerator expansions at regular elements fixing a theta-stable Cartan, for any parameter with the prescribed shifted central character and injective Weyl orbit map. Assume also the polynomial Weyl bound and a regular representative of an invariant Casimir eigendistribution. Take two dominant imaginary compact Cartan parameters, the first regular. A common linear transport to the Cartan in question must preserve normalized coroot evaluations in the sense of `IsCompactCorootTransport`, and the first transported parameter must have the prescribed central character.

`hasCartanRateSigns_of_seed` shows that one can choose coefficients of the regular expansion at each regular $k\exp d$ so every index in their support has nonpositive translated rate on the entire closed chamber of the fixed real roots oriented by $d$. Here $k$ is compact and $d$ is split. The proof is by well-founded induction on split dimension.

* Coroot transport gives regularity and injectivity for the seed orbit. It also gives the implication from negative seed evaluation to nonpositive translated evaluation on each normalized coroot after a common Weyl action.
* At a regular point, choose a defining family of fixed walls, express the germ in coordinates based at $k$, and use polynomial growth on the open families of regular rays. Translation of coefficients preserves this growth. A generic small compact shift lets the same formula continue through the open chamber.
* Each defining real wall has an inverse Cayley Cartan of strictly smaller split dimension. Transport both forms by this same change of Cartan. The infinitesimal character and the coroot condition persist, so the induction hypothesis supplies `HasInverseCayleySigns`. The wall comparison gives matching normal derivatives with coefficients supported on nonpositive translated rates along the closed facet.
* `IsRealWallChamber.nonpos` combines the ray bounds, derivative comparisons and coroot implication to prove the chamber signs. The change of base used nonzero exponential factors, so these signs hold for the original germ. The argument includes the empty wall family.

Finally `exists_signed_cartanSliceNumerator` evaluates the sign at $d$ and reindexes the numerator by inverse Weyl elements to agree with the central projection formula.
