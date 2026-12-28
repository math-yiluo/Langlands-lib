# The relative determinant under extension of the field

The use of geometric semisimple classes in the equisingular comparison of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
II.1.2, pp. 185–186 and II.4.5, pp. 304–305 motivates comparing rational
relative discriminants by a geometric intertwiner. The field extension
argument here is derived from the split weight decomposition.

Let $i:T\to G$ be a homomorphism from a split torus to an affine group of
locally finite type over $F$. Write $P$ for the zero weight space and $Q$
for the sum of all other weight spaces. For an automorphism $\sigma$,
`displacement` is the endomorphism of the **whole** Lie algebra

$$
 B_\sigma=1-d\sigma\circ\operatorname{pr}_{Q\parallel P}.
$$

It is the identity on $P$ and sends $x\in Q$ to $x-d\sigma(x)$. If $\sigma$
fixes $i$ then $Q$ is stable and the ordinary determinant of $B_\sigma$
is `delta`. The proof conjugates the product map on $P\times Q$ by the
addition isomorphism. This computation also applies when the determinant
is zero.

For an extension $K/F$, `displacement_extension` identifies $B_\sigma$
after scalar extension with the operator for the pulled-back group,
automorphism and torus map. The proof uses `weightSpace_baseChange_mem`
on a vector of each weight. Extension of split characters is injective,
so a nonzero weight stays nonzero. On those vectors the comparison reduces
to naturality of the tangent map under base change. The zero weight case
uses the identity operator. Induction on the sum of weight spaces gives the
comparison on $1\otimes x$ for every vector $x$.

`delta_extension` now follows by linearity on the tensor product,
invariance of determinant under change of coordinates and
`LinearMap.det_baseChange`. If two automorphisms fixing $i$ become
intertwined by an automorphism fixing the extended $i$,
`delta_eq_of_geometric_intertwine` applies `delta_eq_of_intertwine` over
$K$ and uses injectivity of $F\to K$. No claim about the existence of an
intertwiner between arbitrary points is needed.
