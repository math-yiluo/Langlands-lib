# Twisted derivative for the symmetric GL parabolic

This is a distributional realization of the selection in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3, Appendix C.2, p. 169, in the setting of twisted characters of Appendix C.3. Write $G_j=\mathrm{GL}_j(E)$ and $\theta_j$ for the pinned twist attached to the continuous field involution $\sigma$ over $F$. The local field data are those of a p-adic field $E$.

Take a smooth finite-length complex representation $A$ of $G_{d+m+d}$ with an involutive extension $T$, and an irreducible admissible $\tau$ of $G_d$, where $d>0$. The outer type is
$$
\tau\boxtimes(\tau\circ\theta_d).
$$
The second action uses the literal pinned transform. Identifying this action with a Galois-conjugate contragredient uses a separate representation-theoretic comparison. `outer_properties` transports admissibility and irreducibility through the topological isomorphism and applies `admissibleExternalTensor`. Use the tensor flip as the extension of this outer type. The involutivity and continuity of the product action then give `selector` by `Selector.ofInvolution`.

`derivative` applies this linear selector to the twisted character of the normalized Jacquet module, in the coordinates $(G_d\times G_d)\times G_m$ of `SymmetricBlocks.jacquetExtension`. The result is a distribution on $G_m$. The measure on the full product is Haar. On $G_m$ the measure is left invariant and finite on compact sets.

For any invariant series, `derivative_series` computes the result as the sum over the fixed irreducible steps, with multiplicity. Each term is the twisted character of the outer multiplicity space. The exchanged pairs drop out of the twisted character by `Selector.apply_series`. This computation does not depend on the choice of a linear extension off the character span. `derivative_independent` takes one series, whose existence follows from finite length and admissibility of the normalized Jacquet module, and evaluates both selectors on it. This proves independence of the product Haar measure with the measure on $G_m$ fixed. The construction concerns a single derivative and does not assert compatibility with endoscopic transfer.
