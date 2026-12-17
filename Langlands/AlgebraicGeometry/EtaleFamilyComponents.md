# Étale component sheaves from families

Ngô, *Le lemme fondamental pour les algèbres de Lie* (Publ. Math. IHÉS
111, 2010), pp. 98–99, describes the sheaves of components of two smooth
Picard stacks on the pointed base. Proposition 5.5.1 interpolates maps
from the cocharacter lattice and Corollary 5.5.4 identifies the resulting
quotients. `EtaleFamilyComponentsStatement` isolates a general criterion
for this identification. It is a derived statement about the small étale
site of a scheme.

For every algebraically closed field of the base universe and every point
$p$ of $X$ over that field, take an abelian group $A_p$. A `Values` assignment
on an étale $U$ gives an element of $A_p$ for each lift of $p$ to $U$.
The groups may be in a larger universe, as occurs for quotients of categories
of torsors. Write $R(U)$ for the assignments made by single families. We
require stability under restriction and the following openness property.
For each pair of families on $U$, equality of their components at any lift
is equivalent to membership of its image in a fixed open of $U$.

`locally R U` consists of assignments which come from a family after passing
to an étale neighborhood of each geometric point of $U$. The requirement
holds on that whole neighborhood. Families on different neighborhoods need
only give the same component values on overlaps.

Let $M$ be an abelian group in the base universe. Assume given surjections
$q_p:M\to A_p$ with kernel $N(x)$ depending only on the image $x$ of $p$,
with the locus of each relation open. Suppose each fixed $m\in M$ gives an
assignment $q_p(m)$ in `locally R U` on every test. The stated conclusion
`Realizes` identifies the geometric stalks of `EtaleRelationQuotient.sheaf N`
additively with $A_p$ so that every germ of the projected constant $m$ maps
to $q_p(m)$. On every test, taking germs with these identifications gives
an injective additive map whose image is exactly `locally R U`. Restriction
uses composition of the lifts, as in the formation of germs. This makes the
comparison sensitive to how components vary in families, even when a test
has several connected components.
