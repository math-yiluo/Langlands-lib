# The two long images and the outer integral

`Rectangle.wingComparison` constructs the normalization comparison in
AGIKMS, Theorem 6.5.1, p. 114, for the six refined integrals of the
rectangle and the one-variable outer integral. Both parabolics and the
representative come from the common split torus and frame.

`UpperSeries.Columns` fixes the two factorizations of the long maps
and the middle identification. `Columns.images` uses the continued
outer integral as the actual arrow between these images. The source
is the outer induction on the single exponent line, and the target
is its Weyl translate.

For the outer radical \(N\), compact subgroup \(K\) and representative
\(w\), `radicalHaar` gives the prescribed mass to
\(\{n\in N:w^{-1}nw\in K\}\). This is a compact open neighborhood of
the identity, since conjugation is a homeomorphism and \(N\) is
closed. Rescale its normalized Haar measure by the positive orbit
mass. The lift need not fix \(K\).

`singleComparison` applies the rational flag comparison with that
measure. It uses the cleared coefficients of the one-variable family
and its integral formula on the initial region. Equality of the two
orbit masses gives the required maximal calibration. In
`wingComparison`, the geometric identifications come from `Wing.flag`,
`Wing.levi_eq` and `Wing.radical`, and `Wing.scalar` recovers the
outer fraction on its own character space.

The comparison takes the two long factorizations and the agreement
of their inducing values, the lattice description of the compact open,
equality of orbit masses, and regularity of the maximal operator at zero.
In a common neighborhood where both multipliers are nonzero it requires
membership in both initial domains and identification of each fraction
with its individual multiplier. It does not require equality of the
normalized operators or an input value for their ratio at zero.
