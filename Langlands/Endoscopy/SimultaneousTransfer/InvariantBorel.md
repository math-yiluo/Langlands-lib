# An invariant cocharacter defining a stable Borel pair

In the geometric definition of twisted semisimplicity in
Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.1.3, p. 5, an adjoint automorphism preserves a Borel pair.
The following construction extracts a fixed cocharacter from such a
pair. It serves to locate the torus when [restricting to a twisted
Levi](SemisimpleRestriction.md) for the constant terms of I.3.1,
pp. 56–57.

For a pair $B,T$ in $G$ and an automorphism $a$ of $G$,
`InvariantBorelDirection` records a cocharacter fixed by $a$ with
parabolic $B$ and centralizer $T$. The theorem `exists_of_inner_power`
constructs one over an algebraically closed field for $G$ connected
reductive, assuming $a$ preserves both members of the pair and some
positive power $a^k$ is inner.

Indeed the element inducing $a^k$ normalizes $T$ and preserves $B$.
Simple transitivity of the Weyl group on the Borels containing $T$
implies that this element centralizes $T$. Choose a regular cocharacter
of $T$ defining $B$ and sum its first $k$ translates, starting at the
identity. The sum is fixed because $a^k$ acts trivially on $T$. Each
translate still defines $B$, hence so does the sum by the root sign
criterion for parabolic inclusion, as in [LeviCentralizer](LeviCentralizer.md).
If a root vanished on the sum, both it and its negative would be
nonnegative on the initial cocharacter, contradicting regularity. The
sum therefore has centralizer exactly $T$ by the generic cocharacter and
maximal torus centralizer theorems.

`fixed_le_torus` applies to any such cocharacter if the full fixed
subgroup is represented by a commutative group scheme. Its image lies
in that fixed subgroup, so every fixed element commutes with the
cocharacter. This proves containment of the full fixed subgroup in $T$
on arbitrary test schemes, without assuming connectedness.
