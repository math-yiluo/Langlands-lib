# Source character on the common shifted orbit

`CommonTwists.Refined.SourceParameter` records a dual cycle presenting the given source character of the rational Levi $M$ through the abelianization of $M$. Here the chosen maximal torus is the one in the placement of the shifted class. The cover is that of the derived group of $M$, independently of the larger group used to compute the weight. This is a hypothesis on the presentation of the source character.

`SourceParameter.toral` uses the stabilizer comparison of the shifted class. Every upper element fixing the initial vector maps to the lower torus and therefore to the chosen torus of $M$. In particular this holds for the covering part $b$ of `InitialSplit` and for the cocycle $g^{-1}σ(g)$ of the transporter of each class. The image of $b$ is Galois fixed.

`InitialSplit.point` expresses the integral row and the initial exponential in the form $gbg^{-1}r$ and $br$ in geometric coordinates. Applying `character_eq_of_toral_commutator` gives `SourceParameter.value` on these two rational points. `SourceParameter.multiplier` gives the value one on their quotient. No lift of the entire upper Levi to $M_{sc}$ is used.
