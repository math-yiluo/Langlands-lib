# Local coefficients of a unitary representation with an admissible occurrence

`Langlands.GodementJacquet.unitaryOccurrenceCoefficients` proves
`UnitaryOccurrenceCoefficientsStatement`. Suppose a group acts irreducibly by unitary operators
on a Hilbert space and each element is a product of an element from the image of the local group
and an element commuting with that image. If an irreducible admissible smooth representation
of the local group has a nonzero equivariant map into the Hilbert space, it detects every
nonzero compact-open fixed space of the local Hilbert action. A coefficient made from two
compact-open fixed Hilbert vectors belongs to the span `biSmoothMatrixCoefficients` of the
occurring smooth representation.

The Library's `exists_occurrence_decomposition` writes the Hilbert space as the closure of the
sum of the ranges of local intertwiners. Projecting each range onto the `K`-fixed space amounts
to applying the algebraic compact average before that intertwiner (`map_averageMap`). If the
smooth representation has no `K`-fixed vectors, the continuous orthogonal projection vanishes
on the dense sum and hence on the entire space.

For a coefficient with left vector fixed by `J` and right vector fixed by `K`, the coefficient
map on a variable right vector first projects onto the `K`-fixed space. This map to functions on
the local group is continuous for pointwise convergence. On a range of a local intertwiner,
the compact average in the right argument gives a `K`-fixed smooth vector. Projecting the
translated vector onto the `J`-fixed space leaves its pairing with the left vector unchanged.
The resulting function lies in the image of the coefficient map from the tensor product of the
dual of the `J`-fixed space and the `K`-fixed space of the smooth representation. That image is
finite dimensional by admissibility and is closed for pointwise convergence. Consequently the
coefficient map takes its values in this image on the whole Hilbert space. Each elementary
tensor gives a smooth coefficient, since a functional on the `J`-fixed vectors extends by the
compact projection to a functional fixed by `J`.

The type I factorization for products of locally compact groups provides the representation
theoretic context for the isotypy argument. See Folland, *A Course in Abstract Harmonic
Analysis*, 2nd ed. (2015), Theorem 7.17, and Getz–Hahn, *An Introduction to Automorphic
Representations* (2024), Theorem 3.10.2 for the type I property of local points and Theorem
5.3.9 for admissibility of the smooth vectors. The stated implication starts with an admissible
occurrence and uses its compact-open fixed spaces. It applies the finite-dimensional argument
to the functions in the coefficient space of Godement–Jacquet, *Zeta Functions of Simple
Algebras* (1972), §3, printed p. 29.
