# The pinned twist of a pointed twisted space

For a connected reductive group $G/F$, `geometricPinning` chooses a maximal
torus defined over $F$ and a pinning over $\bar F$ with that torus. A different
choice of `GaloisPinningData` may be used throughout. The pinning itself need
not be rational. For a split pinned group, `pinningProjection` takes the
quotient by the action of adjoint points using `pinnedAutomorphismGroup`.
For a rational chart with automorphism $\theta$, `pinnedTwist` applies this
projection to $\theta_{\bar F}$. Its value lies in the automorphisms of the
full based root datum, including the character lattice of the center in the
torus data.

`PinnedTwistStatement` states the properties below in the coordinates of any
such pinning. They implement the action of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, I.1.1–2, pp. 3–5,
and compare the finite-order hypothesis of I.1.5, p. 8, with
`SimultaneousTransfer.FiniteGeometricOuterOrder`.

* The pinned lift of a based automorphism is of the form
  $\operatorname{Int}(x)\theta_{\bar F}$ for some $x\in G(\bar F)$ exactly
  when that automorphism is `pinnedTwist`. A change of rational origin leaves
  it unchanged.
* If an inner correction preserves just the torus and the set of simple roots,
  the same based action on characters is obtained. For its torus automorphism
  $\tau$, the forward weight map sends $\chi$ to $\chi\circ\tau^{-1}$.
* The based action commutes with the Galois star action. A positive power of
  the based action equals the identity exactly when a positive power of
  $\theta_{\bar F}$ is inner.
* Composition gives the product with the last automorphism on the left.
  The ordinary chart has trivial based action.

The result applies to group schemes over fields with the indicated affine and
local finite type hypotheses and geometric pinning data. It does not require
a choice of local field topology.
