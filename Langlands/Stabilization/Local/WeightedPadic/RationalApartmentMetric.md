# A common metric for rational twisted descent

`RationalApartmentMetricStatement` concerns a connected reductive group $G$
over a field of characteristic zero, an automorphism $θ$ with a geometrically
inner positive power, and a specified maximal split torus $i:T\to G$.
There are Euclidean coordinates on the real cocharacter space of $T$ such
that the vectors representing the relative roots by inner product form a
`GMFamily.IsRootSet`. Every automorphism of $T$ induced either by a rational
inner automorphism of $G$ or by $θ$ followed by a rational inner automorphism
acts isometrically in these coordinates. The assertion is conditional on the
indicated automorphism preserving the torus.

This is an internal step in constructing semistandard rational chambers. It
combines the invariant weight form of
`Langlands.Endoscopy.Weighted.TwistedCocharacterFormProof` with the relative
root realization of `Langlands.Endoscopy.Weighted.FormRootRealization`.
Here the geometric outer order hypothesis on a rational source replaces the
choice of a finite order pinned representative. Uniformity under inner
correction permits the choice of a preserved minimal parabolic to vary.
