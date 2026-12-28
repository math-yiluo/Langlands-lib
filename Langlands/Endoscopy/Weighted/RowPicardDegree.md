# Relative degree in the lattice of an induced row

Let $R$ realize a center presentation $P'$ in a real system of Levi spaces. At $L$ let $s$ be a linear isometry from the row space onto the relative space. For an additive subgroup $A$ of the common rational vector space commensurable with the lattice of $P'$ at $L$, `rowEquiv` is the additive isomorphism
\[
 A\simeq R.\mathrm{inRow}(L,s,A).
\]
The target uses the pullback lattice of `InducedTruncationLattice`. The formula in `rowEquiv_apply` is $s(\operatorname{rowEquiv}(a))=R.\mathrm{embed}(a)$ after inclusion into the real ambient space.

The span formula `span_embed` puts each embedded vector in the relative space, so we can apply the inverse isometry. Membership in the pulled-back lattice follows with $a$ as witness. In the other direction that same membership condition gives an element of $A$ with the required image. Injectivity of the embedding and of the isometry prove the two inverse identities. Applying the isometry proves additivity and `eq_add_rowEquiv`, which tests translation by a lattice element in common coordinates.

## The degree homomorphism

Take $A$ to be the projected saturation at $L$ for a center presentation $P$ with elliptic relations. The presentation $P$ may differ from $P'$ provided the indicated commensurability holds. Assume geometric component coordinates and agreement between the equations and the monodromy relations, as in `RelativePicardDegree`.

`RelativeDegree.rowValue` composes the relative degree with `rowEquiv`. On a geometric point of the Levi subgroup of components, if the cocharacter $y$ projects to its component, the image of the row degree under $s$ is $R.\mathrm{embed}(P.q(y))$. This follows by the formula above and the descent of $P.q$ through the coinvariants.

`rowRestriction` applies this computation to an equivariant embedding for the degree-zero group. For an integral height with values in the pulled-back lattice it suffices to verify translation by $R.\mathrm{embed}(P.q(y))$ after applying $s$, for representatives $y$ in the saturated relations at $L$. Every element of the acting subgroup has such a representative by definition. The translation test and the exact sequence of `RelativePicardDegree` then give `DegreeFibre.Restriction`, including surjectivity onto the whole row lattice and the kernel condition.
