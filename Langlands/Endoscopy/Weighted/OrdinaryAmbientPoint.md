# One Laurent expansion for an ordinary centralizer and its ambient group

Let $K$ be a field, $R=K[[t]]$ and $F=K((t))$. Suppose two group schemes
$D,G$ over $R$ have generic fibres identified with $J,H$ respectively by
isomorphisms $i,u$ from the latter groups. Write $m_i,m_u$ for the maps from
the generic groups into the models. For a homomorphism $f:J\to H$ and a
homomorphism $j:D\to G$ satisfying $j\circ m_i=m_u\circ f$,
`CompletedLoops.branchPoints_map` compares their effects on points. Given
a field extension $\Omega/K$ and an $F$-isomorphism
$e:L\simeq\Omega((t))$, expanding $f(x)$ using $u,e$ gives the same loop as
applying $j$ to the expansion of $x\in J(L)$ using $i,e$.

This follows from `CompletedLoops.transport_map`, which moves the map of generic
groups through the field isomorphism. The formula `genericPoints_left` and
naturality of the coefficient comparison reduce the identity to the assumed
square after precomposition with the point.

For finite $K$, an ordinary place $P$ over $F$ and an algebraic closure
$\Omega$ of $K$, take $J$ to be the torus of the chosen ordinary orbit, $H$
the ambient group and $L$ the completed maximal unramified field.
`OrdinaryPlace.ambientPoint` uses the expansion chosen for `OrdinaryPlace.point`
by `CompletedLoops.exists_expansion` with the torus model $i$. Thus
`ambientPoint_embed` identifies the embedded torus point with the result of
applying any disc homomorphism inducing the ordinary embedding in the square
above.

`ambientPoint_integral` assumes a universally closed morphism of schemes from
$G$ to the specified ambient integral model over the valuation ring, agreeing
on the generic group via $u$ and the given model identification. Membership in
the completed ambient integral subgroup is then equivalent to membership of the
expansion in the positive loop image. Apply `CompletedLoops.branchPoints_integral`
to the identity on $H$, using preservation of valuation rings by the chosen
expansion, and simplify the map of points induced by the identity.
