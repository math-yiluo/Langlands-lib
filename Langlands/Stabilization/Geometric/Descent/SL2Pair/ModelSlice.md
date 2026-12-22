# The Jordan slice at the quarter turn

For the rational pair in [ModelOrbit](ModelOrbit.md), `modelSlice` gives
a [Jordan slice](../JordanSlice.md) with both central tori trivial. This
specializes the geometry of Arthur, *A stable trace formula II*, §1,
pp. 11–13 and 15, to the height domains of *A stable trace formula I*,
§1, pp. 17–19. The construction uses `CentralizerStatement`,
`Hilbert90Statement`, `RestrictedProductStatement` and `JordanStatement`.

The slice sends a height-domain point $y$ of the model to $s\iota(y)$,
where $s$ is the semisimple lift and $\iota$ is the inclusion from
[Height](Height.md). The identity on the trivial torus respects the two
embeddings by uniqueness and preserves the trivial characters. Cancellation
and injectivity of $\iota$ prove `modelSlice_injective`.

`heightInclusion_commute` applies the local centralizer condition to every
image point. Since the extension is the identity this gives commutation
with $s$ itself. Consequently `modelSlice_conj` intertwines conjugation by
$g$ on the model and conjugation by $\iota(g)$ on the pair.
For $S$ containing the essential places, `modelSlice_shear` identifies
the image of the shear lift by the Jordan product. Substituting into the
conjugation identity places each translated conjugate in the ambient
orbital class with central multiplier $1$ (`modelSlice_shear_orbit`).
