# Changing the pinning of a triplet

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.1.5 (p. 8) and I.1.11 (p. 16), use the character attached to a
central Weil class and identify the pinned data used in a real K-space.
`PinningCharactersStatement` is a compatibility result for this construction
on a single group with two choices of pinning.

Let $G$ be connected reductive in characteristic zero. Write $p,q$ for
geometric pinnings with rational maximal tori $T_p,T_q$. Based transport
of the identity induces a contravariant map $e_*:X_*(T_q)\to X_*(T_p)$.
The first assertion is $\pi_p e_* = \pi_q$ for the two maps to the algebraic
fundamental group of $G$. This uses the comparison by geometric conjugation
in the construction of that fundamental group.

For the locally compact Hausdorff second countable topological field setting
of `LocalCharacters`, use the same Weil projection and torus law in both
coordinates. If two central cocycles satisfy $b(w)(y)=a(w)(e_* y)$ for
all $w,y$, the two pinned homomorphisms take their respective classes to
exactly the same character of $G(F)$. The argument applies to any group
with topology and continuous projection as in `TorusLaw`.
