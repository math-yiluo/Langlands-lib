# Restriction of the spectral map for a pair of Levi spaces

`LeviPhiRestrictionStatement` specializes the diagram in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
III.2.6, printed pp. 335–338, to `SourceLevi` and the twisted height images
of II.1.6. The two compact restrictions are on the ambient space and the
Levi respectively.

`LeviSpectrum` takes a lattice identification $e$ of the realized height
group, of the form given in `HeightLatticeStatement`. The orbital chart is
`orbitalCoordinates e (sourceChart M) 0`, the projection of a lattice
height $x$ is `leviHeight L.L` applied to $e^{-1}x$, and the weighted map
is selected by the unique realization hypothesis in `WeightedPadic.Phi`.
`almostPhi` returns the output to the original orbital quotient.
`compactPhi` uses `WeightedPadic.onCompact` to give exactly the type of
the maps used in the compact invariant recursion. These changes of height
coordinates leave the normalized orbital forms and Haar frames unchanged.

`LeviPhiRestriction` requires compatibility of the two point inclusions
with the Levi embeddings, compatible height injections and translation
maps, and the two compact inversion hypotheses of `PhiRestriction` for the
specified twists. The model and quotient measures are identified with the
respective probability Haar measures. The central character sum uses the
normalization of III.2.6(1).

The result uses `WeightedPadic.HeightCoordinatesStatement` for the change
of lattice coordinates and `TraceSeparates` for the source spectrum.
It gives commutation of the affine projections of heights and existence of
compatible restrictions on the almost compact spaces. The two squares in
`Commutes` compare `almostPhi` and `compactPhi` in the original coordinates.
The compact conclusion supplies the identity needed in `OrdinaryRestriction.phi`
when the corresponding spectral maps are used. Construction of the spectral
data and pointwise inversion for the groups are separate inputs.
