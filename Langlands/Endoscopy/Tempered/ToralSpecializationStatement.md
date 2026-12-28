# Specializing group transfer factors on a fixed torus

For the local transfer near the identity used in AGIKMS Appendix D.3–D.4, one needs admissible group choices with the differential $a$-data of a Lie diagram. `ToralSpecializationStatement` makes the change of point and splitting choices in the quasi-split part of Langlands–Shelstad §3.7.

Work over a characteristic-zero nonarchimedean local field $F$ with an ultrametrically normed separable closure $K$ into which $F$ maps continuously. Fix an ordinary context for $G,S,H$ with $S$ connected reductive. `ChartRows.GroupFactors` gives the group datum over a group $W$ equipped with a topology, the map to $\operatorname{Gal}(K/F)$, pairings, reciprocity data, pinned dual embedding and sections. Compatibility means every pinned dual point representing the Lie datum's distinguished element also represents the group datum's distinguished element under the indicated embedding.

Take a fixed quasi-split choice $A$, admissible at some point of $H(F)$ and its image in $S(F)$ (`Valid`). Assume `ToralAuxiliary` for $A$, including continuity of the root characters, coherence of the two embeddings and continuity of the pairing with a comparison cocycle.

Then `Specializes` holds throughout some neighborhood of zero in the Lie algebra of the torus of $A$ in $S$. For each coordinate $Z$ there, take a torus point on the $H$ side whose image is an exponential of $Z$. Let $a,s_T,I$ witness a splitting factor, with $a_\alpha=d\alpha(Z)$ on the roots and $s_T$ representing the Lie datum's distinguished element under some conjugating identification. Replacing the point, $a$-data and $s_T$ in $A$ gives a valid choice $A'$ at the new point and its image. With the residue-normalized absolute value the product `part` satisfies
$$
\Delta_I(A')\Delta_{II}(A')\Delta_{III_2}(A')\Delta_{IV}(A')
= I\,\Delta_{IV}(A').
$$
The neighborhood can depend on the original torus and auxiliary choice.
