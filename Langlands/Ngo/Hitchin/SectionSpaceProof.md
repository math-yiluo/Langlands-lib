# An affine space representing the linear section functor

`Langlands.Ngo.Hitchin.sectionSpace` proves `SectionSpaceStatement`.
Ngô, *Le lemme fondamental pour les algèbres de Lie*, §4.2.3, pp. 57–58,
describes the Hitchin base on all test schemes and observes that a vector
bundle structure on the coefficient scheme makes the base a finite dimensional
vector space. Evaluation at a chosen point enters later in §5.3.1, pp. 93–94.
The source is `ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.

## The universal family

Write $B=\operatorname{Spec}k$. Let $X$ be proper over $B$ and suppose
`LinearStructure C E` identifies maps into $C$ over $X$ with tuples of
sections of the pulled back modules $E_i$, naturally in the source.
For each quasicoherent $E_i$ with finitely generated sections on affine opens,
`SectionCoordinates.finite_sections` applies proper coherent cohomology in
degree zero to show that $H^0(X,E_i)$ is finite dimensional. Choose a basis
$(b_{ij})_{j\in J_i}$ for each such space. The disjoint union of the $J_i$
is finite since the family is finite. The affine space $A$ over $B$ on
these coordinates therefore has a locally finite type, quasi-compact
structure morphism.

The lemma `represents_of_basis` constructs a parameter over $A$. With
$p:A\times_B X\to A$ and $q:A\times_B X\to X$ the projections and $t_{ij}$
the coordinate functions, its $i$-th section is
$$
\sum_{j\in J_i} p^*t_{ij}\,q^*b_{ij}.
$$
`combination` forms these sums and the inverse of `LinearStructure.equiv`
turns the tuple into a map $\sigma:A\times_B X\to C$ over $X$. By
`uliftYonedaEquiv`, this gives a natural transformation from the presheaf
represented by $A$ to `base X C`.

## Testing the transformation

On an affine test $S$ the transformation sends $a:S\to A$ to the pullback
of $\sigma$ along $a\times_B X$. By `LinearStructure.natural` and
`combination_natural`, its components are the same sums with coefficients
$a^*t_{ij}$. The proof identifies this map with a composite of bijections.
First `targetCoords` identifies $a$ with its tuple of coordinate functions.
Then `combination_bijective` applies flat base change over the field to give
unique expansions on $S\times_B X$ for each $i$. `Equiv.piCongrRight`
combines these bijections, and the inverse linear structure recovers the map
into $C$. `parameterEquiv` accounts for the universe lift on parameters.

Both presheaves are fppf sheaves by `schemeSheaf` and `baseSheaf`.
Consequently `LineHom.isIso_of_bijective_affine` gives an isomorphism on
all test schemes. Applying `SectionSpaceStatement.of_split sectionSpace`
yields the finite type representation for a split presentation without
choosing a point of $X$.
