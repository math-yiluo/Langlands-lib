# Proof of the two criteria for movement

`initialComponentExchange` proves `InitialComponentExchangeStatement`.

In degree one the equivariant terminal projection is the quotient by the
range of the first differential. Its surjectivity and kernel are those of
the underlying ordinary projection. Injectivity in degree zero therefore
gives a short exact sequence for the full group. The terminal model is
irreducible by its equivalence with the assigned sharp model, so all three
classes are defined. Additivity and cancellation give

$$
[\pi]+[\tau]=[\pi]+[T],\qquad [T]=[\tau].
$$

Detection of irreducible classes gives an equivalence from the terminal
object $T$ to the model of $\tau$. Transport along the supplied realization
and passage to isomorphism classes identify the dual label.

For the plane, a nonzero intertwiner on the identity component between the
distinct irreducibles makes $\tau$ equivalent to the nontrivial quotient
twist of $\pi$, by the index-two alternative. Thus its character is minus
that of $\pi$ on outer tests. If the dual label were fixed, the rank-one
sign in `Computes` and the raw trace formula would give
$\Theta_\pi(f)=-\Theta_\pi(f)$ there. The characters of $\pi$ and $\tau$
would agree on all such tests. With the given intertwiner,
`ComponentAssignment.equiv_iff_outer` then gives a full equivalence,
contrary to distinctness.
