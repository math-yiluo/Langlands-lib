# One finite quotient on the pointed anisotropic base

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§5.5.1–4 and 6.2.1, passes from the cocharacter lattice to a finite group acting on perverse cohomology. Here is an explicit bound for the two [cocharacter quotient sheaves](../Hitchin/ComponentSheaves.md). Let $G$ be the finite ambient monodromy group acting on the lattice $M$. Suppose the subgroup labels $(I,H)$ vary monotonically on a frontier stratification and $M^H=0$ at every point. Then the projections onto both sheaves factor uniquely through the constant sheaf of
$$
M / |G|M.
$$
The resulting maps are epimorphisms. The bound allows varying subgroups and uses the same finite group on all strata. It need not be optimal.

For `order_mem_neutralRelations`, the sum of the $H$-translates of $m$ is invariant, hence zero. In the coinvariants this gives $|H|[m]=0$. By Lagrange's theorem $|G|m$ belongs to the neutral relations. The [inclusion of relations](../Hitchin/ComponentRelationsProof.md) gives the same assertion for the full model.

`HasComponentReduction` expresses the factorization with its compatibility and uniqueness. For each étale test, $|G|M$ lies in the intersection of the relations at all points of that test. Map a residue class to the class of any representative modulo this intersection. These maps commute with restrictions and give the required factorization after sheafification. Reduction from the constant lattice is an epimorphism before and after sheafification, so the factorization is unique. The original projections are epimorphisms by [the component sheaf theorem](../Hitchin/ComponentSheavesProof.md), so each factor is also epic. `componentReductions` combines these facts with finiteness of the reduction of a finitely generated lattice by the positive integer $|G|$.

The theorem concerns the quotient sheaves defined by the labels. Its application to the Hitchin fibration uses their geometric identification with the Picard component sheaves and the factorization of the action through components.
