# Restricting normalized induction from a disconnected Levi

Let $K$ be an open subgroup of index two in $G$, with an involution
$\epsilon$ outside $K$. Suppose $P=MU$ is given by `IndexTwo.Parabolic`,
so $U\subseteq K$, and $\epsilon\in M$. Write $P_0=P\cap K$ and
$M_0=M\cap K$. For any smooth complex $M$-representation $A$,
`Parabolic.stableRestriction` gives the natural isomorphism

$$
  \operatorname{Res}^G_K i_P^G A
  \simeq i_{P_0}^K \operatorname{Res}^M_{M_0} A .
$$

This is a function model calculation for the disconnected Levi in
AGIKMS, Appendix B.3. Both inductions are normalized. The functor on
the right uses `leviIntersection` to identify the two descriptions of
$M_0$. There is no irreducibility hypothesis on $A$ or its restriction.

Since $G=PK$, `stableModel` identifies smooth induced functions by
restriction. The equality `restriction_inducing` identifies the inducing
actions, including the half-modulus. After this transport, `stableIso_eval`
still gives ordinary evaluation at $k\in K$. Applied to a map of
coefficients this formula proves the naturality square pointwise.

The positive half-modulus takes value one on $\epsilon$ because its
square is one and the character comes from nonnegative real units.
The Levi projection fixes $\epsilon$, so `inducing_epsilon` identifies
the inducing operator there with $A(\epsilon)$. By covariance,
`stableIso_epsilon` gives the outside action in the restricted model as

$$
  f(k) \longmapsto A(\epsilon) f(\epsilon k\epsilon).
$$

In particular the outside action retains the choice of extension on
the Levi coefficient.
