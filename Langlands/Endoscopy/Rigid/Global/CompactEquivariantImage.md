# Compact images of equivariant lattice maps

Let $L$ be a lattice with finite integral basis $b_i$, and let
$\pi:J\to C$ be a continuous homomorphism of commutative groups with
discrete kernel $P$. Assume $J$ is a topological group and $C$ is
Hausdorff. Let $N$ be a closed subgroup of $C$ contained in the image
of a compact set $K\subset J$. Consider an action $A$ on $L$ and
continuous endomorphisms $B_g$ of $J$ preserving $P$, indexed by the
same group as $A$. Assume only finitely many pairs $(A_g,B_g)$ occur.

`equivImage` consists of maps $L\to N$ obtained by applying $\pi$ to an
equivariant homomorphism $L\to J$. `isCompact_equivImage` proves this
subgroup is compact in the product $C^L$. The motivating case is the
projection from idèles to idèle classes, with $N$ the norm-one classes,
in the degree-one comparison of Kaletha, *Global rigid inner forms and
multiplicities of discrete automorphic representations*, §3.5. The proof
is a general argument about the lifting condition on a finite basis.

## Proof

Extend a tuple $a$ of basis values multiplicatively by `basisProduct`,
writing the resulting map as $l_a$. Choose a finite list of operators
realizing all pairs. For each selected $g$ and each basis index $i$ form
$$
 d(a)_{g,i}=l_a(A_g b_i)/B_g(a_i).
$$
The map $d$ is continuous and preserves division. Its value is trivial
exactly when $l_a$ is equivariant, by equality on a basis. Thus a tuple
can be corrected to give an equivariant map with the same projected basis
values exactly when $d(a)$ belongs to $d(P^I)$, where $I$ indexes the basis.
This latter set lies in a finite product of copies of $P$, a closed discrete
subspace of the corresponding product of copies of $J$. Every subset of
that subspace is closed in the ambient product.

The correctable tuples in $K^I$ therefore form a compact set. Projecting
$l_a$ pointwise by $\pi$ is continuous. Intersect its image with the closed
set $N^L$. This gives exactly `equivImage`, since each basis value in $N$
has a lift in $K$, and correction preserves the projected map on all of $L$.
