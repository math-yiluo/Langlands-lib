# Spherical trace replacement for unramified unitary similitudes

`UnramifiedSimilitudeSphericalTraceReplacement` uses two finite families with
complex coefficients. The lower family consists of irreducible admissible
representations of \(G(F)\). The upper family consists of irreducible
representations of \(G(L)\rtimes\langle\sigma\rangle\) with admissible
restrictions to \(G(L)\). Equivalence is tested on the lower representations
and on the upper restrictions, with pairwise inequivalence in each family.
The cyclic action is the datum's action of period dividing its degree.
For an irreducible upper restriction, the generator must fix the hyperspecial
fixed space pointwise. When the restriction is spherical this fixes its
spherical line. An irreducible cyclic extension whose restriction is
reducible permutes the irreducible summands cyclically, giving a zero
trace on the generator component.

The antecedent compares the two weighted trace sums for every regular
elementary parameter of exact cyclic norm at the two hyperspecial levels.
Continuity of the action and the openness witnesses for the two saturations
are inputs to the elementary functions. In both sums the ambient Haar
measures give the hyperspecials volume one. `Character.distribution`
integrates the lower test in the lower representation and takes its trace.
`twistedDistribution` takes the trace of the integrated upper test
composed with the action of the distinguished generator.

The conclusion compares the same sums on every `IsNormPair D f φ`.
These functions are hyperspecial bi-invariant and their normalized Satake
transforms agree under pullback of torus characters by the norm. This is
the pair form of Labesse's comparison for the image of the spherical
base-change homomorphism. Labesse's adjoint-type condition applies to
unitary similitudes because their centre is the restriction of scalars
of the multiplicative group from the quadratic algebra. Hilbert 90 then
gives surjectivity on rational points to the adjoint quotient.

J.-P. Labesse, *Fonctions élémentaires et lemme fondamental pour le changement
de base stable*, Duke Math. J. **61** (1990), §5, Proposition 9,
printed pp. 527–528. `labesse-1990-fonctions-elementaires`, SHA-256
`ed3c59b43f7e2c6f32efe820c599801ee196cd7c699626771216b5e8316eff5f`.
