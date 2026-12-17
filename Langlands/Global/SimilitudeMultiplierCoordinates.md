# Coordinates for the multiplier on a similitude slice

`sliceMultiplierCoordinates` embeds the common multiplier quotient as a set
in $\mathbb R^\times\times\mathbb A_f^\times$. First use the injection of
the quotient by the kernel into the adelic points of $\mathbb G_m$. Split
the corresponding idele into its infinite and finite components, and identify
the infinite component with a real unit. For finite component $c$, divide
the real component by the square of `finiteMultiplierNormOneScale c`. The
finite coordinate stays fixed, so this last operation preserves injectivity.

The two `hasSliceMultiplierCoordinates` theorems give the same coordinates
for the original and twisted maps. Each map comes from a scheme morphism
pulling back the target character to the multiplier. By `characterUnits_comp`
its idelic value is the multiplier of the lifted slice point. As in
`SimilitudeCharacterSlice`, naturality under the two adelic projections and
`characterUnits_schemeMultiplier` compute that idele. The inverse slice map
restores precisely the real scalar above, as in
`SimilitudeSliceNormMultiplierComponents`. Its square in the real multiplier
therefore cancels.

For any map with these coordinates, `HasSliceMultiplierCoordinates.mem_ker`
identifies membership in the kernel of the range restriction with both
multipliers being one. `HasSliceMultiplierCoordinates.image_prod` describes
the image of $U\times K$ when $U$ is nonempty and has real multiplier one.
It is the inverse image under the coordinates of $\{1\}\times\mu_f(K)$.
For the reverse inclusion one picks any element of $U$ and a lift from $K$,
then uses injectivity of the coordinates.
