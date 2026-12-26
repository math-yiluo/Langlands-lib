# Enumeration of the components of a real Levi space

Fix a real K-Levi space with support $\Pi'$, a base component $i\in\Pi'$, and a `LeviCover` $B$ of its parabolic pair. Put $M=M_i$ and let $\theta_M$ be the automorphism given by the rational origin of its Levi space. The component map sends $j\in\Pi'$ to the projected class of the simply connected cocycle of a lifted comparison from $j$ to $i$.

`KLeviEnumerationStatement` asserts existence of a family of such comparisons and, for any choice, bijectivity of
$$
\Pi'\longrightarrow
\mathrm{im}\big(H^1(\mathbb R,M_{SC})\to H^1(\mathbb R,M)\big)
\cap H^1(\mathbb R,M)^{\theta_M}.
$$
The target `FixedClasses` quotients simply connected cocycles with fixed projected class by equality in the cohomology of $M$. The bijection is independent of the family of comparisons for the given cover. The final clause states the same enumeration at the level of representatives, using `Frame.SameImage`.

This is the indexing assertion in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.3.5, pp. 64–65, proof of (1). Assembling the group and space maps into a frame is separate from this assertion.
