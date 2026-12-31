# Comparing the two twisting parameters

The normalized character laws use the [torus correspondence](../TransferFactor/ToralRelativeStatements.md) through the descended reductive pairing. Inverting the character in the renormalized convention requires no extra pairing hypothesis.

`omegaCharacter` proves [OmegaStatement](Omega.md). The argument transports the conjugation cocycle first and then recovers the specified parameter from it.

## The central correction

`lift_conjugation` lifts $a'=D.\mathrm{cocycle}$ through the dual centre chart $j$, using its image condition. Evaluating the matrix cocycle identity at a section of the endoscopic extension and using equivariance gives the cocycle identity on the lift $c$ by injectivity.

Write the central element of `D.cohomologous` as $j(t)$. Its orientation matters. The relation is $a'(w)=a(w)j(t\,{}^wt^{-1})$. Solving for $a$ gives the representative $c\cdot\partial t$ with $\partial t(w)={}^wt\,t^{-1}$. The proof `recover` performs this calculation with conjugation by the continuous section. Its matrix formula gives continuity of $a$, and the embedding property gives continuity of the lift. `cocycle_mul` and `cocycle_boundary` give the cocycle identity. Equivariance for all lifts then gives `IsCocycle` in matrix coordinates. The embedding is injective, so the representative is unique.

## Passage to characters

Normalization by either the identity or inversion is involutive, multiplicative and compatible with precomposition. Thus the [reductive pairing laws](ReductivePairingProof.md) pass to `Corresponds`. In `corresponds_change` the coboundary has trivial character, so multiplying the parameter by it preserves the character. Uniqueness for the new parameter gives the reverse implication. `omega_iff` uses the uniqueness of a lift in the chart, giving the comparison of the two matrix representatives. The inverse relation is definitional, and the identity parameter is represented by the boundary of the identity.
