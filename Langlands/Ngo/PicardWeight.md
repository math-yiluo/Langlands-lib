# From the local cup character to a Picard weight

`Langlands.Ngo.PicardWeightStatement` isolates the comparison of character values in Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS **111** (2010), §1.7, Lemma 8.2.4 and Proposition 8.2.5, pp. 143–146. It is a conditional formulation with complex coefficients and geometric Frobenius. The comparison takes place before integrating the Lie lattice test.

Let $P$ be the Picard presentation of a Lie orbit with centralizer $J$, write $s$ for the automorphism of the Picard points, and let $Y$ be the Galois module of cocharacters. Fix an isomorphism $c$ from the coinvariants of the Picard points under $s$ to the Galois coinvariants of $Y$. For a fixed complex dual point $\xi$, `PicardData.picardWeight` evaluates $\xi^{-1}$ on $c([p])$. The inversion accounts for the convention in `IsTwistCharacterComparison` that geometric Frobenius evaluation gives the inverse of the cup-normalized class.

`HasWeightCoordinates` requires a subgroup $I$ and an element $\mathrm{Fr}$ of the Galois group with the following data and properties.

* The centralizer over the closure satisfies `TrivialOnInertia`. Maps from the $I$-fixed group and centralizer into the extended points respect the centralizer embedding. The group map carries $\mathrm{Fr}$ to the extended action on points and respects translates of the base point that are rational.
* An isomorphism $e$ from local torus cohomology to torsion in the twist coinvariants satisfies `IsFrobeniusComparison` with the centralizer map and the Picard quotient. The same $e$ and $c$ satisfy `IsTwistCharacterComparison`, including the compatibility with the local cup product and the character extension property.

The conclusion `WeightComparison` gives invariance under $s$. If the values of a local character $\chi$ are the cup values for $\xi$, its value on the invariant of each transporter equals the Picard weight on the projection of $g^{-1}\sigma(g)$ for any extended representative $g$ of that translate. This is `MatchesWeight` in `Langlands.Ngo.KappaPicardMass`. Every local character also admits some fixed dual point giving this matching. The existence of the coordinates for a given integral model is a separate question.
