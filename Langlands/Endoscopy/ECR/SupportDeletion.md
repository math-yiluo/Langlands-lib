# Single support losses in the total derivative

This is a derived construction for the ordinary support calculation in Appendix C.3 of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin. It uses the graded integral Grothendieck ring of general linear groups with normalized induction. Write $Z$ and $S$ for polynomial evaluation at segment socles and special quotients respectively.

Let $D$ be the total Bernstein–Zelevinsky derivative for a unitary additive character $\psi$. The ring map `SupportGrading.expansion` tags each input irreducible with its supercuspidal support, applies $D$ to the coefficient, then subtracts the support of each output irreducible from the tag. For a supercuspidal datum $\rho$, `supportDeletion` extracts the coefficient at the singleton $e_\rho$. Write this operator as $\delta_\rho$.

`expansion_X` uses the two terms of the total derivative of a segment socle. The original term has degree zero, and the shortened socle has degree $e_{\mathrm{last}(\Gamma)}$. At length one the shortened term is the unit. Hence the expansion after $Z$ agrees on generators with `endExpansion` followed by evaluation and the inclusion of nonnegative support degrees into integral degrees. Equality of ring maps and injectivity of the inclusion allow coefficient extraction using `coeff_endExpansion`. This proves

$$
 \delta_\rho Z(q)=Z(\partial_{\mathrm{last},\rho} q).
$$

Since $Z$ is onto, the resulting operator is independent of $\psi$ and satisfies the product rule on all classes. The adjusted Aubert involution $t$ satisfies $tZ=S$ by its action on generators. This also proves that $S$ is bijective. The conjugate `dualDeletion` therefore satisfies

$$
 t\delta_\rho t S(q)=S(\partial_{\mathrm{last},\rho}q).
$$

It too satisfies the product rule. If all these conjugate operators kill a class, injectivity of $S$ and the common kernel theorem for `endDerivation` show that the class is an integral multiple of the rank-zero unit. Identification with projections of Jacquet modules requires further representation-theoretic comparisons.
