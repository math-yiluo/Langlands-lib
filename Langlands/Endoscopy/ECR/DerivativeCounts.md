# Ordinary Jacquet counts and the twisted derivative

This module connects the symmetric Jacquet construction to the multiplicity argument in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3, Appendix C.2 and Corollary C.4.2. Write $G_j=\mathrm{GL}_j(E)$ for a p-adic field $E$, with continuous field involution $\sigma$ possibly equal to the identity. Let $A$ be a smooth finite-length representation of $G_{d+m+d}$ with an involutive extension $T$. Choose an irreducible admissible representation $\tau$ of $G_d$ with $d>0$.

`jacquetCount` evaluates an ordinary occurrence test on the ordinary character of the normalized Jacquet module of $A$ in $(G_d\times G_d)\times G_m$ coordinates. The test is extended linearly from admissible irreducible characters by `OccurrenceTest.counter`. The count uses the product Haar measure and has values in $\mathbb C$. Its definition requires no twist.

In `derivative_dual_series` the fixed-step expansion of the twisted derivative uses the outer representation
$$
U=\tau\boxtimes(\tau^\vee\circ\sigma)
$$
with `dualFlip`. Gelfand–Kazhdan gives the change of outer model `outerEquiv` via `pinnedDualEquiv`, and `Selector.changeOuter` verifies the selection rule with that model using exactly the original linear map. `Selector.apply_series` then gives the expansion on any invariant series.

* `derivative_zero` proves vanishing if the ordinary count of constituents with nonzero $U$-multiplicity space is zero.
* `derivative_signed` assumes this count is one and the count with multiplicity space equivalent to an irreducible admissible $\pi$ of $G_m$ is nonzero. The derivative equals the twisted character of any chosen involutive extension of $\pi$ up to one sign for the entire distribution.

Both results apply the finite-length criteria of `CountedFactor` to `jacquetExtension` with the transported selector. Admissibility and finite length of the Jacquet representation follow from those of the smooth finite-length input. The actual counts for a particular $A$ and the normalization of the sign remain separate questions.
