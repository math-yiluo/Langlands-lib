# Strata for a pointed family of cameral normalizations

`Langlands.Ngo.Hitchin.pointedStratification` proves
`PointedStratificationStatement` for every universal family in the statement.
It uses `cameralNormalizationRepresentability` to compare the given family
with one whose projection has the required geometric properties.

## Comparing universal families

Let $U$ be the generically regular open. The cameral moduli theorem gives a
universal family over $p' : N' \to U$ for which the projection is separated
of finite type and bijective on geometric points. Given the universal family
over $p : N \to U$ in the hypothesis, classify each family by the other.
Each classifying pair consists of a base map and a compatible map of
normalizing curves. These pairs compose by pasting pullback squares. To
check equivariance on a test scheme, first map its point to the middle
curve and then apply the two equivariance conditions in succession.

Each composite is a classifying pair from a universal family to itself.
The identity pair is also cartesian and equivariant, so uniqueness makes
both composites identities. On bases this gives an isomorphism
$e : N \simeq N'$ over $U$. Thus $p = p' \circ e$ has the three asserted
morphism properties of separatedness, local finite type and quasi-compactness.
Postcomposition by $e$ is a bijection on points with values in any field,
so $p$ also bijects geometric points.

## Pullbacks and strata

The parameter scheme is Noetherian since it is of finite type over a field.
Its open of parameters regular at the mark is Noetherian as well. The
pointed base $P$ is finite over this open by pullback of the finite cameral
cover, hence Noetherian. Pulling $p$ back along `forgetToRegular` gives the
pointed projection $f : N \times_U P \to P$. Separatedness and finite type
are stable under this pullback. Given a point of $P$ over an algebraically
closed field, its image in $U$ has a unique lift to $N$. Pairing the two
points gives a lift to the pullback, unique by the two projections.

Apply `Langlands.AlgebraicGeometry.radicialStratification` to $f$. Over each integral
stratum the finite surjective universally injective map induces a
continuous closed bijection, hence a homeomorphism. Its source is therefore
irreducible. The image under the other projection is nonempty and connected,
so it lies in the connected component of any one of its points. When the
base is irreducible, `FrontierStratification.exists_generic` supplies a
greatest label with open dense stratum. Antisymmetry gives uniqueness.

For any morphism $Y \to P$ with $Y$ Noetherian, the pullback of $f$ is again
of finite type and the same argument gives a bijection on geometric points.
Applying the stratification argument anew over $Y$ allows the strata to
change under base change.
