# Twisted transport for discrete support

Let the irreducible ordinary representation $\pi$ of a tempered pair embed in normalized induction of a discrete series $\sigma$ on a Levi $M$. Write $m:M\to G$ for the inclusion, $\theta$ for the source automorphism and $\omega$ for the source character. Under `AdmissibleCharacter`, `twisted_transport` produces a rational element $z$, an automorphism $\beta$ of $M$, and a linear equivalence $T$ of the inducing space satisfying

$$
m\circ\beta=\operatorname{Int}(z)\circ\theta\circ m,\qquad
\sigma(\beta(x))T=\omega(m(x))T\sigma(x).
$$

Thus `twisted_symmetry` proves the existence clause of `Support.Rigid`. This is an internal application of uniqueness in `temperedIrreducibleDiscreteSeriesUniqueness`.

## The two embeddings

`sourceCharacter` uses continuity to obtain an open kernel. A cocharacter realizing the parabolic and Levi identifies the radical with the dynamic unipotent subgroup. A contracting element conjugates each given radical point into the open kernel. As the kernel is normal, `radical_le_ker` follows. Consequently `normalizedInductionCharacterTwistIso` transports the twisted embedding of $\omega\pi$ to induction of `leviTwist`, the twist by $\omega\circ m$. Restriction to the literal Levi image agrees with this character through the Levi point isomorphism. Irreducibility is preserved by twisting and `isSquareIntegrableModCenter_unitaryTwist` applies for every Haar measure since $\omega$ has norm one.

For the second embedding the operator at the origin identifies $\omega\pi$ with $\pi\circ\theta$. Pull back the given embedding by $\theta$. `GroupTransport.inductionIsoApp` gives normalized induction for the parabolic embedded by $\theta^{-1}$ after its original inclusion. Under this transport the two parametrizations of the Levi image identify the inducing representation with the original $\sigma$ on $M(F)$.

## Comparing supports

The common representation $\omega\pi$ is irreducible. Discrete support uniqueness gives $g$ and $\beta$ with $\theta^{-1}\circ m\circ\beta=\operatorname{Int}(g)\circ m$ and an intertwining equivalence from the restricted twist to $\sigma\circ\beta$. Composing with $\theta$ gives the first formula with $z=\theta(g)$. Linearity gives the second formula with the character on the original Levi argument.
