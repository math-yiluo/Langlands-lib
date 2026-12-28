# Uniqueness for real tori

Fix a continuous projection from a topological group \(W\) to the absolute
Galois group of \(\mathbb R\) and reciprocity maps satisfying
`IsWeilReciprocity`. The theorem `normalized_real_eq` proves that any two
correspondences satisfying `IsNormalizedTorusLLC` for these same data agree.
This proves the uniqueness part of the real correspondence, conditional on
the stated reciprocity properties. It does not assert existence.

## Evaluation on rational points

For a commutative group scheme \(T\) over a field \(F\), a cocharacter
\(\nu\) over \(F\) gives a homomorphism
\[
    \texttt{rationalCocharacterValue}\ F\ T\ \nu \colon F^\times \to T(F).
\]
It identifies a unit with a point of \(\mathbb G_m\) using
`Gm.algebraPointsEquiv` and `rationalCoeffEquiv`, then applies the map on
rational points induced by \(\nu\).

For a field extension \(K/F\), `extend_rationalCocharacterValue` computes
the extension of this point to \(K\) by evaluating the base-changed
cocharacter on the image of the unit. The comparison
`cocharacter_baseChange_value` adapts the base change calculation in
`Langlands.GroupScheme.Torus.CocharacterFieldValue`. Under the canonical
isomorphism of the two test schemes over \(F\), the points of
\(\mathbb G_m\) attached to the same \(K\)-unit correspond by naturality
of `Gm.pointsEquiv` and the identification of global sections of an affine
scheme. The base change formula for cocharacters then gives the desired
identity. Applying naturality in the test algebra gives the extension
formula for \(F\)-units.

## Generation by images of induced tori

Write \(\Omega=\overline{\mathbb R}\). For each real torus \(T\),
`real_point_decomposition` gives, for every \(x\in T(\mathbb R)\),
\[
                x=\nu(-1)\,N_{\Omega/\mathbb R}(y)
\]
with \(\nu\) defined over \(\mathbb R\) and \(y\in T_\Omega(\Omega)\).
Indeed, `realTorusNormRepresentatives` gives this description after
extension of \(x\), with a Galois-invariant cocharacter over \(\Omega\).
The cocharacter descends by `galoisInvariantLattices`. The extension formula
identifies the first factor, and `GaloisPoint.extend_norm` identifies the
second since the two automorphisms are the identity and the unique
nonidentity automorphism. Injectivity of extension gives the equality of
rational points.

The first factor comes from the split torus \(\mathbb G_m\). For any split
torus, `induced_of_split` uses the trivial splitting extension and a basis
of the character lattice. The second factor is the image of a point of
\(\operatorname{Res}_{\Omega/\mathbb R} T_\Omega\) by
`GaloisNorm.norm_rationalPoints`. This source is induced by
`induced_of_algClosed` and `AffineWeil.isInducedTorus_commGroupScheme`.

For each central parameter, pull both characters back along each of
these two morphisms. Naturality identifies the pullbacks with the two
assignments at a common pulled-back parameter. They agree by
`normalized_induced_eq`. Multiplicativity and the decomposition give equality
on every real point, and `toTorusLaw_assign_symm` returns the equality to
cocharacter cocycles and affine points.
