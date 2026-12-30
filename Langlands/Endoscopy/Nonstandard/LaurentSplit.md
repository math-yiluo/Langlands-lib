# Transporting the split characteristic

`LaurentSplit.exists_vector` is the split calculation used for the
characteristic of a Laurent parameter. Let $k$ and $F$ map to a common
field $L$. Write $S$ for the pinned torus of $H/k$ and $j:S\to H$
for its inclusion. Given a commutative group scheme $T/F$ with a map
$i:T\to G$, the hypothesis on $\varphi:H_L\simeq G_L$ and $t:S_L\simeq T_L$
is $\varphi^{-1}\circ i_L=j_L\circ t^{-1}$. Suppose $g\in G(L)$ carries
the given vector $x$ to $di(z)$ under the adjoint action. The toral
point $X$ for the root datum $D$ satisfies
$$
X(e\eta)=[\epsilon]\,(\eta_L\circ t^{-1})(z)
$$
for each character $\eta$ of $S$, where $e$ identifies the pinned root
datum with $D$ and $z$ is viewed as a dual-number point of $T_L$.
The conclusion gives a vector $y$ of $H_L$ mapping to $x$ under
$d\varphi$ and the base change comparison. Its characteristic in the
coordinates of $D$ is the image of $X$ under the Weyl quotient map.

The proof pulls the given tangent back along the inverse isomorphism.
The identity `Lie.targetMapLinear_inv_hom` shows that this gives a preimage.
The kernel comparisons under scalar extension commute with the adjoint
action. Applying the inverse isomorphism to the conjugacy equation and
using the commuting square therefore gives a conjugacy equation in
$H$ over $L$.

The lemma `tangent` evaluates a character of the pinned torus after
base change and composition with the inverse torus isomorphism. Taking
the coefficient of $\epsilon$ gives `IsToralTangent` for the point
obtained from $X$ by the root datum equivalence. By
`IsCharacteristicMap.adjoint_eq` it suffices to compute the
characteristic on this tangent. In `toral_value`,
`IsCharacteristicMap.toral_eq` computes it as the Weyl quotient.
Equivariance of the cover under the root datum equivalence converts the
result back to the quotient of $X$.
