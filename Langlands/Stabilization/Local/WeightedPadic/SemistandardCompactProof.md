# A single special compact for the semistandard charts

`semistandardCompact` proves `SemistandardCompactStatement` by combining the
special-vertex and Moy–Prasad results in the Library. The initial choice of a
vertex precedes the choice of any cocharacter defining a Levi.

## The Lie lattice

In `apartmentLattice` take the depth-zero Lie filtration at an apartment point
$x$. The span formula `moyPrasadLieSpan` identifies it with the full lattice
coming from the smooth Moy–Prasad model. Adjoint compatibility transports the
filtration on the building from $x$ to $kx$. Every element of the special
compact fixes the image of $x$ in the building, giving equality of lattices
under the adjoint action.

For a cocharacter $\xi$, let $V_+$ and $V_{\le 0}$ be the sums of the torus
weight spaces on which the pairing with $\xi$ has the indicated sign. View
them as modules over the valuation ring. The equality
`lieFiltration_eq_sup_rootLie` writes the lattice $L$ as the sum of the
centralizer part and integral relative root parts. The first lies in weight
zero. Each root part for $\alpha$ belongs to the sum of weight spaces for
positive integer multiples of $\alpha$, so the whole part lies on one side
of the sign decomposition. This includes the case of a multipliable root.
Thus

$$
L \subseteq (L \cap V_+) + (L \cap V_{\le 0}).
$$

Membership in this sum yields the two required integral summands.

## The ambient group and its Levi subgroups

Rebase a valid Bruhat–Tits assignment at the given maximal split torus and
take the compact $K$ at a special vertex. A generic chamber refining the zero
cocharacter gives the compact maximality, Weyl representatives and parabolic
factorization from `availableSimultaneousStandardBasis`. The factorization
and representatives imply splitting for every cocharacter by
`mul_mem_iff_of_weylRepresentatives`. The algebraic parabolic products in both
orders follow from `availableIwasawa`.

For each $\xi$ choose a generic refinement using
`exists_generic_standardFace_realizing`. Its standard face Levi represents the
centralizer of $\xi$. At the original vertex, `availableSpecialLeviCompact`
identifies the preimage of $K$ in that Levi with the compact at a special
vertex of a Levi apartment with the same torus. In `availableData` this gives
maximality and Weyl representatives by `availableCompactCore`, products by
`availableIwasawa` and a Lie lattice by `apartmentLattice`.

Finally `liftLevi` uses the isomorphism between two representatives of the
same centralizer. The isomorphism respects both the inclusion and the torus
map, so the image compact is precisely the requested preimage. Maximality
and Weyl representatives transport along the isomorphism. For the products,
pull a parabolic and a point back through the inverse, then map both ordered
factorizations forward. The differential maps the lattice to a finitely
generated module with full span, intertwines the adjoint actions and sends
each weight space into the corresponding weight space. Splitting follows
directly from the ambient splitting since the inclusion sends centralizer
and unipotent points to the corresponding ambient subgroups.
