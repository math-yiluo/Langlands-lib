# Excluding norms near an exceptional Levi row

The comparison of constant terms in Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. I, I.4.11(i), pp. 95–96, involves regular points in a Levi whose ambient images may fail the strong norm condition. The result here excludes such images from the closure, along the regular auxiliary Levi, of the norms of a compact regular source set. The argument is for nonarchimedean local fields of characteristic zero.

`NormData.normRegion S` consists of rational target points related to some rational source point in $S$. `TargetLevi.downPoint` takes an auxiliary Levi point to the ambient base group by inclusion and projection, with no ambient regularity requirement. For compact $S$ consisting of points with regular models, `TargetLevi.away_normRegion` gives a neighborhood of each regular auxiliary Levi point with nonstrong ambient image whose image misses `normRegion S`.

## Keeping one target coordinate

At a strong target point $z$, the full centralizer is a torus. Choose a maximal torus containing it and conjugate that torus geometrically into the pinned target torus. In the resulting coordinate, the normalized image of $z$ lies in the pinned torus since the normalized element itself fixes $z$. The same coordinate works on the entire translate by the centralizer, by multiplication. This is `coordinate_at`.

For any fixed coordinate, `compact_fixed_near` uses a source slice near a regular point. Take a compact neighborhood on which the translated centralizer elements retain the geometric stabilizer. `compact_pinnedNorm` bounds the normalized parameters of the translates in a compact set of strong norms. The fixed target coordinate is a closed embedding, so taking its preimage gives a compact strong set containing all the related target points already in this coordinate. A finite subcover gives `compact_fixed` for a compact regular source set. Consequently `away_fixed` excludes these norms on the centralizer translate near any point outside the strong locus.

## Pullback to the Levi

The map `downPoint` intertwines twisted conjugation and carries centralizer translates into centralizer translates. On the slice through the given auxiliary Levi point, either all regular points have nonstrong image or one has strong image. In the first case there are no norms of regular source points on that slice. In the second case the regular points of the slice have equal centralizers, so `away_fixed` applies with the strong image as base point of the translate. `RegularSlice.near` then covers a neighborhood by rational twisted conjugates of these slice points. Transport of regular models and conjugation of the norm diagrams give the desired exclusion on the whole neighborhood.
