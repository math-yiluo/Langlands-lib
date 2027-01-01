# A morphism of group schemes from framed modifications

In Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math.
IHÉS 111 (2010), §4.15, pp. 84–85, local Picard classes give global
torsors by modification. The proof of Proposition 4.15.1 uses the
homomorphism to the global Picard factor to choose the lattice. This
module derives a morphism into a represented **framed** group from
families of framed torsors on affine tests.

Let $P$ be the local Picard functor acting on a Springer functor, with
`SpringerLattice` data $A$ over a field $k$. Write $G$ for the reduction
of $P$ in this data. Fix a marked parameter and a commutative group on
the coefficient scheme. `AffineFraming` gives a framed torsor $D(V,l)$
for each $k$-algebra $V$ and $l\in P(V)$. It requires isomorphisms of
framed torsors under extension of scalars and for multiplication, the
latter expressed using a contracted product. Only existence of the
isomorphisms is needed. The construction of these families by patching
and their comparison with unframed gluing are separate geometric problems.

Given a rigidified representation $E$, `AffineFraming.hom` constructs a
homomorphism $G\to E.\mathrm{group}$. On an affine test its value at $g$
is the point classifying $D(V,l)$, where $l$ is the image of $g$ in
$P(V)$. This formula (`hom_apply`) determines the homomorphism uniquely
(`hom_unique`). The proof uses the following steps.

1. The natural point map of the reduction and `point_natural` for $E$
   turn the restriction isomorphisms into equalities on points. Fullness
   of the spectrum functor on algebras gives naturality against every
   morphism between affine tests.
2. `AffineTest.exists_glue` constructs the scheme morphism. The reduction
   map on points is multiplicative by `SpringerLattice.compatible`, and
   `point_product` identifies contracted product with multiplication in
   the representing group. Checking equality on affine tests proves the
   multiplication identity on every scheme. Neither group needs to be
   affine.
3. On a reduced algebra `hom_picard` inverts the reduction bijection and
   recovers the framed class of every $l\in P(V)$. The construction of the
   morphism itself used the forward map on all algebras.

For finite $k$ and quasi-compact $E.\mathrm{group}$, `geometric_glue`
applies this identity after finite-index refinement and extension to an
algebraically closed field $K$. Given a homomorphism $j$ from the pulled
back group to a geometric rigidified representation for a smooth group,
projecting $l\in P(K)$ and applying residual gluing gives exactly the
point of $D(K,l)$ lifted to the base change and mapped by $j$.
