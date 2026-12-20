# The paired action on restriction to the connected subgroup

`Langlands.Endoscopy.Tempered.ResidualNaturalityStatement` concerns the orthogonal restriction in AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, Remark 1.6.2 on pp. 22–23 and Remark D.2.2 on p. 182. It isolates a compatibility needed when applying the residual factor calculation of Lemma 6.3.1, pp. 106–107, to connected inducing classes.

Write $G$ for the full residual group, $H$ for its open identity component and $\pi_a$ for the chosen model of the full label at a packet occurrence $a$. Assume that equal full labels have equal pairings. This holds, for instance, if the map from occurrences to full labels is injective. Given a component representative $s$ and $\epsilon\in G$, put

$$
A_a=\langle s,\pi_a\rangle\pi_a(\epsilon).
$$

The conclusion `ResidualNatural` says that **every** $H$-intertwiner $f$ from $\pi_a|_H$ to $\pi_b|_H$ satisfies $f A_a=A_b f$. This applies to the projections onto summands as well as to maps comparing different occurrences. The individual $A_a$ can implement a nontrivial automorphism of $H$.

For groups other than the even orthogonal row, $H=G$ and `ResidualComponent` takes $\epsilon=1$. In the even orthogonal row assume the following data.

* A character $\chi$ is $1$ on $H$ and $-1$ on its complement. An involution $e$ lies outside $H$. Use $\epsilon=1$ on the kernel of the determinant of the component vector, and $\epsilon=e$ elsewhere.
* Full characters are linearly independent and tests admit the splitting in `ComponentTests`.
* A `DetTwist` on full labels has a `PacketAction` on occurrences. In particular the pairing at $s$ changes under this permutation by $(-1)^{\det s}$. This precise rule is an input beyond stability of the packet under determinant twisting.

To see the role of the hypotheses, split $f$ into the two parts for the involution $f\mapsto \pi_b(e) f \pi_a(e)$. The positive part intertwines the full actions. The negative part intertwines one full action with the determinant twist of the other. If it is nonzero, irreducibility gives an equivalence with this twist. The character law on the two components and independence identify its full label with the one specified by `DetTwist`. The change in the pairing then cancels the sign from commuting past the outer involution. This argument uses a single choice of $e$ for the action and the packet convention.
