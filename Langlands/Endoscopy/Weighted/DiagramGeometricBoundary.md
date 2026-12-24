# Geometric boundary equations from comparison of pinnings

This is the geometric half of the boundary comparison in
`DiagramSignedModel` for the torus term of Mœglin–Waldspurger I.6.3(13).

`WeylCup.TwistedCoordinates` fixes the two torus embeddings, the twisted
origin and the differential formula. The convention for `TwistedSpace.conj`
is $x^{-1}yx$. Thus `places` uses the inverse of the conjugating element
to express $gyg^{-1}$ at the origin. Changing $g$ to $j(v)g$ multiplies
the point coordinate by $d(v)$. The proof expands the two actions at the
origin, uses commutation on the torus and applies injectivity. The parallel
calculation `Normalizers.change` uses the action of the ambient word and
`normalizerRatio_boundary` on the cochain.

`Placement.GeometricInput` describes a common signed input by a semisimple
point, numerical root data, and the ratio of ambient and Lie words times
the common inversion product. `PinningTransport` assumes a homomorphism
transporting the rational pinnings, torus and words, compatibility with the
action, agreement of numerical rows, and the placement of the same point.
The two conjugators differ on the left by the image of a torus element $v$.

`geom₁` gives the point equation. For `geom₀`, assume adapted data, the
semisimple root values, the shifted group coroot formula and the Lie
coroot formula. Factor the cochain by `geometric_ratio` and transport the
root product by `map_combined`. The common root characters kill $d(v)$,
so the vector of arguments agrees with that of the common input. The
normalizer calculation then gives the cochain boundary of the same $v$.
The construction of these pinning transports for particular diagrams and
the dual parameter comparison are separate from these implications.
