# Transport of the refinement and the torus pairing

This module derives the compatibility of the pairings in Kaletha's formula (5.1) from the quotient descriptions of the tori, the coroot description of the algebraic fundamental group and the naturality in `IsKalethaTorusFamily`.

Let $\varphi:S_1\to S_2$ be the isomorphism of centralizer tori induced on geometric points by conjugation. The two identifications of the finite subgroups with $Z$ give an isomorphism $a:Z_1\to Z_2$. Conjugation fixes the image of $Z$ pointwise. In `bandSquare` we check the resulting square on geometric points after the second torus inclusion, then use extensionality for the finite source in characteristic zero and cancel the inclusion.

Write $q_i:S_i\to\bar S_i$ for the quotient maps. The square shows that $q_2\circ\varphi$ kills the kernel of $q_1$, using the kernel description of the fppf quotients. `descend` applies fppf descent for homomorphisms. `descendIso` descends the inverse as well and checks the two composite identities after precomposition with the quotient maps. The resulting isomorphism $b$ satisfies $b\circ q_1=q_2\circ\varphi$.

Let $f_i:U_i\to S_i$ be the admissible isomorphisms and $r_i:\bar S_i\to\bar H$ the maps in the refinement. Precomposing with $q_1\circ f_1$ reduces $r_2\circ b=r_1$ to the comparison of the $f_i$ and the compatibility of the inclusions $U_i\to H$. Cancellation gives `barSquare`.

The two torus projections to $\pi_1(\bar H)$ may use different conjugations to the chosen maximal torus. After inserting $b$, their difference is measured by a normalizer of that torus. `sub_mem_corootImage` shows that the two resulting cocharacters agree modulo the coroot image. This proves `projection_eq` and makes the two evaluations of the same refinement agree on corresponding cocharacters.

Finally `pairing_eq` chooses a cocharacter representing the inverse image of the first class under the torus family. [`ybarPlus_mk_latticeMap_mem_torsion_of_comm`](QuotientTorusPairing.md) shows that its image under $b$ represents a torsion class as well. Indeed, the square for $q_i$ maps each Galois difference in the defining span to another such difference, so the same integer annihilates the new class. Naturality identifies it with the inverse image of the transported cohomology class. Evaluating the refinement using `projection_eq` gives
$$
\langle\varphi_*c,s_2\rangle=\langle c,s_1\rangle.
$$
