# Parabolic pairs at an aligned centralizer

The two inclusion problems of `LeadingChambers` have a common solution. Write $G$ for the ambient group, $M$ for its given Levi with roots $S$, $H$ for the leading centralizer with roots $T$, and $j$ for its inclusion. `Inherited.Centralized.Aligned.comap_pair` compares two rational parabolics with given restricted charts for their Levis. If the Levi root lists are $U$ and $U\cap T$ with $S\subseteq U$, and the two integral pairings have the same nonnegative roots on $T$, then both the parabolic and the Levi in $H$ are the inverse images under $j$ of the corresponding subgroups in $G$.

## One cocharacter in both apartments

Use `Chart.Restricts.exists_cocharacter` in `FacetChamberDictionary` for each parabolic. The first cocharacter has zero pairing on $S$. Hence $M$ is contained in its dynamic centralizer by `Restricts.le_centralizer` in `FacetApartmentParabolic`. In particular the change of marking given by alignment centralizes that cocharacter. `Chart.InApartment.rechart_of_centralizer` verifies directly on torus points that the original pairing survives the change of marking.

The restriction of the recharted ambient apartment to $H$ lifts this cocharacter to $H$ with the same pairing. Compare the lift with the cocharacter chosen for the second parabolic. The nonnegative root sets agree by hypothesis. The zero root sets agree because the second Levi list is $U\cap T$. The sign criteria in `FacetApartmentSigns` identify the dynamic parabolics and centralizers. Their inverse image formulas for a closed subgroup now give both assertions.

## The two applications

* For a face, `exists_face_pair` uses `Parabolic.mem_roots_iff` and the intersection of the parabolic list with $T$. The Levi inclusion factors through the ambient face Levi. `ParabolicPair.ofContainment` also factors the parabolic inclusion by representability of its range. Cancellation against the closed inclusions gives the two commuting squares.
* For a chamber, take $U=S$. The two chamber sets are assumed to be given by points with the same underlying real cocharacter. `Inherited.chamberOf_nonneg` tests the nonnegative sign by excluding the opposite root from the positive set, including the case of a zero restricted root. The equality of cocharacters gives the required signs on $T$. `exists_chamber_map` uses the given map of the two original Levis in the factorization.
