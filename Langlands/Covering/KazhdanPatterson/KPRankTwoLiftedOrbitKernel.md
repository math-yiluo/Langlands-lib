# The lifted orbit as a function of a base conjugator

Let $p:G\to H$ be a surjective homomorphism with central kernel. For $x\in G$, `liftedConjugate` sends $g\in H$ to $a^{-1}xa$ for a lift $a$ of $g$. Centrality gives independence of the lift. This function is continuous when $p$ is an open quotient map of topological groups.

Suppose a group maps by $\sigma$ into $G$ and embeds by $\iota=p\sigma$ onto $\Delta\subset H$. Write $Z$ for the centralizer of $\iota(\delta)$. The lifted conjugate of $\sigma(\delta)$ is invariant on the left under $\Delta\cap Z$, since the conjugation identity for a rational element descends through the injection $\iota$ and lifts by the homomorphism $\sigma$.

`projectedClassKernel_eq_periodization` identifies the projected class kernel with the periodization of the test applied to this lifted conjugate, from $\Delta\cap Z$ to $\Delta$. The proof follows the coset enumeration of `rationalClassKernel_eq_series`. Each rational conjugate determines a unique coset of the rational stabilizer, and lifting a product evaluates the corresponding summand. This formulation of the projected class kernel allows a nontrivial action of the full centralizer, as needed for covering orbits.
