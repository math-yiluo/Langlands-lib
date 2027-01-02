# Central Lie measures in the covering calculation

`CoveringCentresStatement` gives the measure calculation in the remark on p. 832 of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, VII.5.9. It uses the torus diagram VII.5.2(1)–(2), p. 816, and the normalization in VII.4.1(2) and VII.4.2(ii), pp. 796–798. The statement is derived at the level of additive groups of semilocal Lie algebras, after taking the differentials on $F_V$.

In `Diagram` let $G,H,J$ denote the Lie centres of $\bar G,\bar H,G'_\epsilon$ respectively. The Cartan on the left of the diagram is written $(G\oplus H)\oplus A$, using the identification of the torus of $\bar H$ with the inverse image in $\bar G_{\rm SC}$. On the right it is $J\oplus B$. The two Cartans of the derived covers are $A,B$. The full torus isomorphism and its restriction to the derived Cartans are input, including the commuting square. `project` takes the first coordinate after applying the full isomorphism with zero derived argument. `back` does this for the inverse. The assertion derives that these maps are continuous additive inverses by passing to the quotients by the derived Cartans. No claim is made that the full map preserves a specified complement.

For the three globally defined centres `Centre` records the reference additive Haar from a top form and the scalar data in VII.4.1(2). Its measure is that reference measure multiplied by

$$
 (\ell^V)^{-1}\prod_{v\notin V} L_v(\rho,1)\,|K_v(\mathbb F_v)|\,\operatorname{mes}(\mathfrak p_v\mathfrak k_v).
$$

Convergence and positivity are part of the data. The inputs in `Calibration` are the matching of the **reference** forms on one measurable set of finite positive volume, multiplicativity of the leading and local $L$ factors from the direct sum of the representations, the lattice volume identity VII.4.2(1), and the two counts from the reduction sequence just above VII.4.2(2). In that sequence $f$ is Frobenius minus the identity on the finite kernel $\Xi$, and $n$ counts the image on residue-field points. The fixed subgroup and the group of coinvariants have the same size by the finite endomorphism formula. This gives VII.4.2(2), hence multiplication of the two convergent products. Uniqueness of Haar measure extends the reference equality from one set. These hypotheses isolate the arithmetic and top-form inputs of the lemma, including the good reduction needed outside $V$.

For a branch, `Inner.identify` is the identification of its local centre $Z$ with $G$ by the inner twist. As on p. 831, give $Z$ the transported measure. The conclusion `Inner.Compatible` identifies the pushforward of the product on $Z\oplus H$ with the normalized measure on $J$ and conversely. This involves no global form of $G_{\eta[d_V]}$ and no global Tamagawa measure on that local group. The realization of the Cartan diagram and the identifications for particular inner twists are additional geometric inputs.
