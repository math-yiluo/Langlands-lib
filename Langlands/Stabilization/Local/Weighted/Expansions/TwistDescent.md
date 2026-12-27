# Descent of a representative through the centre

`TwistDescentStatement` isolates the central coboundary argument in
Mœglin–Waldspurger, volume I, III.2.3, p. 325. It produces the initial
`TwistExtension` used by `UntwistingStatement`.

In the notation of the source, write a rational point of the twisted
space as $g_0 e_0$ with $e_0$ central over a splitting field. If
$\sigma(e_0)=z(\sigma)^{-1}e_0$, then
$g_0^{-1}\sigma(g_0)=z(\sigma)$. The element denoted by $b$ in Lean
models the image of $g_0$ in the initial extension over that field.
The map `e` in Lean is the inclusion of the rational extension group
in the group over the splitting field.

The formulation uses an infinite ground field $k$, a field extension
$L/k$ and a finite subgroup $\Gamma$ of the $k$-automorphisms of $L$.
The group $B$ has a multiplicative $\Gamma$-action, and $e:H\to B$
is injective with image the fixed points. `CentralUnits` supplies an
equivariant embedding $z:A^\times\to Z(B)$, where $A$ is a
finite-dimensional commutative $L$-algebra with a semilinear action.
The intended induced-torus model is a product of copies of $L$ with
the coordinates permuted by Galois and the field action on the values.
The model and the initial extension from [79], §1.3 (6)–(7), cited in
III.2.3, are inputs.

The initial closed embedding $i:G\to H$ has image the kernel of a
continuous homomorphism $q:H\to T$ to an abelian group. The groups
$G,H,T$ have topologies. Assume $b$ implements the twist on $e(i(G))$
and $b^{-1}\sigma(b)$ belongs to the indicated central subgroup for
every $\sigma$. The conclusion supplies a rational $t$ implementing the
same twist with $e(t)=b z(a)$ for some unit $a$, and packages it with
the original $i,q$. Any other rational lift in this coset differs from
$t$ by a central element of $H$. This last observation records the
ambiguity in the choice of central correction.
