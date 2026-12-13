# Transport of quotient measures

The geometric terms of the simple trace formula involve two left quotients. The orbital integral lives on the quotient by the centralizer, and the volume is the mass of the quotient of the centralizer by its rational subgroup. A projection between the groups can induce a homeomorphism on the first quotient while retaining a kernel on the second.

Let $p:G\to D$ be a proper continuous homomorphism taking $S$ into the closed subgroup $T$. Suppose the ambient measures and the subgroup measures push forward under $p$ and its restriction `kpTraceSubgroupProjection`, respectively. Assume compatible quotient measures in the sense of `Langlands.QuotientIntegration.IsCompatible`, with the invariance, positivity, finiteness on compact sets and topology hypotheses in the declarations.

* `kpTrace_quotient_integral` compares a real compactly supported continuous test on $T\backslash D$ with its pullback to $S\backslash G$. Lift the test to $D$ by `exists_positiveLifting_of_isMulRightInvariant`. Properness gives compact support after pullback to $G$. The subgroup pushforward identifies the two fiber averages. Applying compatibility twice reduces the result to the ambient pushforward.
* `kpTrace_quotient_measurePreserving` uses regularity of the quotient measures and uniqueness from compactly supported tests when the induced map is a homeomorphism.
* `kpTrace_quotient_mass` applies the integral comparison to the constant one function when the target quotient is compact. It compares real masses and does not require injectivity on the quotient.

These are consequences of the quotient integration lemmas, independent of any classification of good conjugacy classes.
