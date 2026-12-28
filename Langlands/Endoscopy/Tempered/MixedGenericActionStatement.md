# Connected restriction and the generic coefficient with mixed blocks

`Langlands.Endoscopy.Tempered.MixedGenericActionStatement` is a conditional application of the product comparison in `MixedLeviActionStatement`. Its purpose is the scalar in [AGIKMS, arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), Appendix D.2, pp. 181–182. The argument combines the extension convention of §§1.7 and 1.10, pp. 24 and 29–30, the product test method of Lemma 6.3.1, pp. 106–107, and the Whittaker equation of Theorem 1.8.1(1), p. 27.

## Full inducing spaces

Use a `ProperInduction` with its actual GL product and residual parameter $y$. The GL slots need no individual self-duality. The action of the full lift on the Levi is $(g,h)\mapsto(\theta(g),\epsilon h\epsilon^{-1})$. In particular the residual shift is already included. Assume the following data.

* The residual parameter is tempered with zero Arthur element. The residual ECR2 input is at strictly smaller degree in the indicated group. Equal residual labels have equal pairings.
* `ResidualComponent` specifies the residual representative at $s$, including the determinant data in even orthogonal type. `MixedLevi.Compatible` compares the extensions for determinant partners in that case.
* One GL test detects the twisted trace of the GL extension $U$. With this test fixed, each allowed residual test has a matching sum of tensors giving the product identity of `MixedLeviActionStatement`. For a number of tensors different from one the corresponding tensor relation is required.
* The GL extension fixes all functionals for the specified GL character. `SignedResidualGeneric` gives the residual generic hypotheses, including detection when $s$ is outside the plus subgroup.

## Restriction and induction

Let $H$ be the GL product times the residual identity component. The coordinates $\alpha$ from the Levi of $P$ to $H$ carry the chosen Haar measure to the restriction of the product measure and the action of the lift $d$ to the given full action on $H$. The inducing character on $U_0$ realizes each of the two given characters on its own axis. Split the pullback $\sigma_b$ of every full inducing occurrence, and tag each summand by an equivalent model $\pi_c$ in a finite list. Every tag must occur.

The conclusion supplies equivalences $E_c:d\pi_c\simeq\pi_c$ compatible with **every** embedding into each $\sigma_b$, indeed with every intertwiner. For each $b$, the twisted trace on the full Levi on a test pulled back to $H$ and extended by zero equals the sum of the twisted traces for $E_c$ over all the summands of $\sigma_b$, with repetitions. Every inducing Whittaker functional on $\pi_c$ is fixed by $E_c$.

For the connected inductions assume the stated closedness, open cell and character conditions. At each induction admitting the specified Whittaker functional require both functional spaces to have rank one, smoothness of the indicated inflation, compatible Jacquet values with the nonvanishing conditions in the statement, and the Whittaker equation for the normalized intertwiner. Then the resulting self-maps satisfy `FixesGeneric` for the given splitting. If the inductions are admissible and exactly one tag gives an induction admitting a Whittaker functional, the sum of their twisted characters decomposes with a unique generic occurrence. Its coefficient and the sum of generic coefficients are both one.

The trace equality here concerns individual full inducing occurrences. The ambient and stable packet averages in Remark D.2.2, p. 182, have their own indices. No multiplicity or index relating the sum over tags to either ambient average is asserted. The statement also leaves the transfer identities, the geometric coordinates and the analytic equation as inputs.
