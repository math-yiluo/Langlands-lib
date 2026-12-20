# Assembly of functors on finitely many components

Let a finite family `P` give a category decomposition of smooth complex
representations of a group. Let $F_i$ be smooth endofunctors. With $X_i$
the component extracted by `blockFunctor`, `SmoothRep.blockAssembly` sends
$X$ to the pointwise product of $F_i(X_i)$ and acts coordinatewise on maps.
The carrier universe is chosen to contain the index type. The construction
uses `Aubert.FiniteProduct` for the smooth action and the finite-length
argument. Projection to every coordinate detects equality of maps, giving
the functor laws and inheritance of additivity and complex linearity.

`blockAssembly_preservesShortExact` assumes each $F_i$ preserves short
exact sequences of finite-length objects whose last object lies in `P i`.
Component extraction gives precisely such sequences. The resulting product
sequence is exact by choosing lifts coordinate by coordinate. If each $F_i$
preserves finite length, so does the assembly.

For additive $F_i$ and $X$ in `P i`, the identity on each of the other
factors is zero. Projection to coordinate $i$ is then injective and
surjective. `blockAssemblyIso` follows this projection with the image of
the component inclusion under $F_i$. It identifies the product with
$F_i(X)$, naturally for maps in `P i`. In particular, irreducibility of
$F_i(X)$ implies irreducibility of the assembled object there.

The argument is internal to the smooth category. Its intended application
is the support-dependent choice of terminal degree in AGIKMS v3, Appendix B,
Definition B.2.2 and Theorem B.2.3(1), pp. 157–159.
