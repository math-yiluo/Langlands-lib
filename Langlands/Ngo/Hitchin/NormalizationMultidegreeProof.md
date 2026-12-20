# The multidegree equivalence for a reduced projective curve

`normalizationMultidegreeProof` proves `NormalizationMultidegreeStatement`.
Let $Y$ be reduced, projective and pure of dimension one over an algebraically
closed field $k$. Write $\xi:Z\to Y$ for the given normalization with $Z$
locally Noetherian. The quotient `lineComponents Y` identifies line bundles
related by chains of connected families. We compute this quotient by moving
point ideals in the open where $\xi$ is an isomorphism.

## The component maps

Projectivity gives properness, and finiteness of $\xi$ makes $Z$ compact.
Its open connected components thus have a finite index set $C$. For $c\in C$
write $i_c:X_c\to Y$ for the inclusion of the component scheme followed by
$\xi$. By `component_geometry`, $X_c$ is an integral smooth proper curve.
`componentDegree` gives a homomorphism $d_c$ on `lineComponents Y` by
pullback along $i_c$ and degree. The descent to this quotient uses local
constancy of the fiber Euler characteristic on a connected parameter scheme,
as proved in `LineDegreeDescent`. The homomorphism $D$ with these coordinates
is `normalizationDegreeHom`.

## The point classes

Choose the dense open $U\subseteq Y$ in `IsCurveNormalization`, so that
$\xi^{-1}U$ is dense and maps isomorphically to $U$. Each $i_c^{-1}U$ is
nonempty by density and openness of the component. Its map to $U$ is an
open immersion. The images cover $U$ by surjectivity of the restricted
isomorphism (`cover_component`). They are pairwise disjoint by injectivity
of the same map (`separate_components`).

For each $c$, `chartClass` gives a point ideal class on $Y$ with image
$a_c$ in the quotient. Every closed point of $Y$ in the corresponding open
image has invertible ideal with that same image $a_c$. This equality uses
the family of graph ideals on the product with the connected open curve.
Pullback to $X_c$ gives a rational point ideal of degree $-1$. Pullback to
$X_e$ for $e\ne c$ is trivial by disjointness over $U$. Thus $D(a_c)$ is
the negative of the $c$-th standard basis vector.

The complement of $U$ is finite by `finite_compl`. If a subgroup of the
quotient contains every $a_c$, its inverse image under `lineClass Y` contains
the ideal class of every closed point in $U$. By `Multidegree.generated`
this inverse image contains the whole Picard group. This generation lemma
uses a common ample twist and removes points from effective Cartier divisors
by ideal quotients. Surjectivity of `lineClass Y` now shows that the $a_c$
generate the quotient.

## The inverse

The group calculation `lattice` uses the homomorphism
$$B(z)=\sum_{c\in C}(-z_c)\,a_c.$$
Evaluating each coordinate gives $D(B(z))=z$. The coordinate calculation
also gives $B(D(a_c))=a_c$. The equalizer subgroup of $B\circ D$ and the
identity therefore contains all generators, so $B\circ D$ is the identity.
The proof also works for an empty index set.

Composing $D$ with `lineClass Y` gives a surjection from the Picard group
whose fibers are exactly the classes of the quotient. Applying
`lineComponentsEquivOfSurjective` gives the additive equivalence.
`normalizationDegreeHom_classOf` identifies its value on every line bundle
with the specified `normalizationMultidegree`.
