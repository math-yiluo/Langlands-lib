# Arthur’s factor on a p-adic Weyl arrow

This is the scalar comparison in the decomposition at the start of AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, Appendix A.6, proof of Proposition 1.7.2, with the Weyl normalization of §1.7. The application here concerns p-adic fields. The archimedean case is separate.

Let $x$ lift the relative signed element $a$ from a standard parabolic $P$ to $P'$. The frame is faithful and reads $x$ as the prescribed monomial matrix. Write $L,M$ for the respective Levi data, with $M$ standard. Assume the standard nilradical weights computed by `ArthurNormalization.nilradicalWeights` are `positiveWeights` at each endpoint and the separating root Levi formula `WeightPartition` holds at the source. Then `PadicArthurInversionsStatement` identifies the weights of $P$ absent from $x^{-1}P'x$ with

$$I=\{\beta\in\operatorname{positiveWeights}(L)\mid -a\beta\in\operatorname{positiveWeights}(M)\}.$$

For any continuous family of Weil–Deligne pairs $A_\beta$ indexed by weights (continuity refers to each Weil action), set $s_\beta=\sum_i t_i\beta(\mathrm{wt}_i)$ for supplied block coordinates and complex parameters $t_i$. Let $\Lambda$ be the product of the Langlands constants over the inverted reduced labels of `RelativeInversions.multiplier`. With the conventions of `PadicClassical.Constants`, the two quantities in the conclusion are

$$\operatorname{arrowAt}(t)=\Lambda^{-1}\prod_{\beta\in I}\epsilon(s_\beta+1/2,A_\beta),\qquad
\operatorname{weylFactor}(t)=\Lambda\prod_{\beta\in I}\frac{L(s_\beta,A_\beta)}{\epsilon(s_\beta,A_\beta)L(1+s_\beta,A_\beta)}.$$

The first equals `PadicClassical.arrow` at zero twist. Their product is `normalizingFactor` for `frameWeightData` on the ordered pair $(P,x^{-1}P'x)$ with the same pairs, block coordinates, additive character, self-dual measure and Frobenius. Thus the comparison also applies when the pairs are the exact weight subpairs used by `PadicArrowProductStatement`.

These are identities of the indicated expressions with Lean’s total division. Only the invertible Langlands constants need cancellation. The statement makes no regularity claim at a pole. Identifying the pairs and the twist coordinates of a particular inducing representation, verifying the geometry hypotheses, and continuing the intertwining integrals are separate inputs.
