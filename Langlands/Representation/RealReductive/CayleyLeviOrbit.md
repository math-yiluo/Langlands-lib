# Faithfulness of restriction on the wall fiber

`wallLeviActions` is the finite image of the ambient normal-line stabilizer
under restriction of inverse Weyl actions to the Levi Cartan. The theorem
`exists_representative_of_mem_wallLeviActions` realizes each member by an
element of the full compact subgroup of the norm-one Levi using
`CayleyLeviRotation`.

Suppose $G$ is connected, the distinguished root $\beta$ has coroot
generator equal to the Cayley normal, and $S\cup\{\beta\}$ and
$S\cup\{-\beta\}$ are positive systems. Then `wallLeviWeylMap_injOn`
proves that restriction distinguishes all the indices in the fiber.
Consequently `wallKernelSum_eq_actions` sums the normalized compact Levi
terms once per distinct action.

The proof constructs a point regular for all compact roots on the wall.
The inverse Cayley root is noncompact because its root vector has real
part the nonzero split coroot, which lies in the noncompact summand of the
Cartan decomposition. For regular points $x,y$ defining the two chambers,
put
\[
X=-\operatorname{Im}\beta(y)\,x+\operatorname{Im}\beta(x)\,y.
\]
Both coefficients are positive. Every compact root positive at $x$
belongs to $S$ and remains positive at $y$, hence at $X$. The opposite
roots remain negative. The formula also gives $\beta(X)=0$. Thus $X$ lies
in the image of the Levi tangent. If two restricted actions agree, the
quotient of their representatives fixes $X$. Triviality of its Weyl class
follows from `compactWeylGroup_mk_eq_one_of_compactRegular`.
