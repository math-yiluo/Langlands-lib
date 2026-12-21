# Separation from compact-level spectral counts

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.5.1, pp. 1205–1206, use the Fourier coefficient of a selected
trace and sum at fixed infinitesimal radius. `CountedSeparationStatement`
compares this construction at height zero to the canonical right action
and the proper Levi operators, simultaneously for a set of pairs of
infinitesimal and away Hecke characters. The imaginary radius is
`infinitesimalRadius` for the given archimedean Cartan frame.

Choose a distinguished image label $s$ and build `ProperFamily.terms`
there. Its transfer and return operators satisfy `Realizes` and `Standard`.
For every restricted tensor in the family, the test and its restriction
in the slice coordinates are integrable. At every radius, the coefficients
indexed by pairs of that radius are absolutely summable and have sum
`atRadius` on the image labels. At **each** image label $j$ the coefficient
with the same ambient operators satisfies `DiscreteTermSeparation`.
The main term compresses the integrated right action with the character
shift of the sliced test, composed with the twist $U$, to `levelSelectedParts`
at `canonicalLabel` for $j$. When $\xi=1$ the label stays $j$. The
remainder is the finite sum of traces of the trace-class `fibreOp`
compressions, with `LeviDatum.coefficient` as weight. It equals the
integral of `mwSum` for any realizing transfers and standard return maps.

The input `CountedDiscreteSpectrum` for the main action and for each
character-twisted induced source requires a full orthogonal resolution
of the compact-level fixed discrete part by finite-dimensional smooth
eigenspaces with polynomial counts. It allows infinite-dimensional
selected spaces. `CountedDiscreteSpectrum.rows` and
`distinctLabels_of_zero_extension` supply the estimates used in
`EllipticSeparation` from this hypothesis. The hypotheses also include
the normalized datum, slice, proper family with `ProperInputs`, finite
index types, and a matching outside level. Existence of these data,
including the spectral counts, is separate. The set of pairs may be a
subset. Identifying the sum with a particular full expansion requires
covering its labels.
