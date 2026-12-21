# Fubini for the Jacquet integral of a refinement

AGIKMS v3 §1.8 (p. 27) gives the Jacquet integral used to define the induced Whittaker functional. For the equality of the individual local coefficient with the one in the smaller Levi in §2.3 (p. 42), `ArchimedeanStages` uses an outer Jacquet integral. This module derives that integral in a common convergence region from compatible representatives, characters and measures.

Let $a,c,d$ be the inner, outer and refined Jacquet cells and denote their long representatives by $w_a,w_c,w_d$. `CellProduct` requires $w_d=w_cw_a$, containment of both the conjugated inner domain and the outer domain in the refined domain, and compatibility of the characters under the same conjugation. Its chart sends $(y,n)$ to $w_c y w_c^{-1}n$. Direct multiplication gives

$$
 (w_c y w_c^{-1}n)^{-1} w_d = n^{-1}w_c y^{-1}w_a.
$$

`character_chart` factors the character into the inner and outer characters. When the chart pushes the product of the two s-finite measures to the refined measure, the full absolute convergence hypothesis gives an integrable pulled-back kernel. Fubini, with the inner variable integrated first, implies integrability in the outer variable as well. Evaluation of the inner integral at each level yields `CellProduct.outerJacquet`.

`outer_of_continues` applies this calculation to `levelSection` on the intersection of the inner and full convergence regions. It does not assert that these regions intersect for unrelated families, or identify the iterated integral at a point where the inner Jacquet integral requires continuation.
