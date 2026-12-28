# Composite transfer as the source of a twisted GL block

`CompositeSourceStatement` is a derived step for the inducing operators in AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv 2410.13504v3, §1.10 pp. 29–30 and Appendix D.2 pp. 181–182. Lemma 6.3.1, pp. 106–107, motivates checking a proposed operator by transfer. For a composite datum the value to check is a **product** of two stable packet distributions, extended additively to sums of tensors. The inputs for this case come from `CompositeTemperedCycleMatchStatement`. The operator comparison uses `ExtensionDeterminationStatement` and the injective Whittaker model. The output feeds `GLCycleSourceStatement`.

## Inputs

Let $Q$ be the composite chart of two tempered keys of total degree $n$. Write $\theta=\mathrm{glTwist}(\sigma,n)$ for the continuous involution of $\mathrm{GL}_n(E)$. The topological group isomorphism $\alpha$ to the chart preserves Haar measures and intertwines the twists. The admissible irreducible $\pi$ is equivalent to the chart representation pulled back along $\alpha$. Its space of $(N,\chi)$-functionals is spanned by a specified nonzero $\omega$. Assume that every test on the chart matches a finite sum of tensors.

The descent uses the following independent hypotheses, with the topological and measure assumptions of `CompositeTemperedCycleMatchStatement`.

* A middle chart $Q_0$ satisfies `ProductIdentity`. This includes agreement and simultaneous nonvanishing tests for the auxiliary factors used in cancellation. A Haar and twist compatible chart identifies the middle representation $\rho_{\mathrm{none}}$. Its prescribed operator agrees through a surjective presentation with a Whittaker twist on that presentation, whose indicated functional spans its Whittaker space.
* Given a middle extension descending that twist and fixing every middle functional, twisted induction supplies an extension on $\pi$ fixing every $(N,\chi)$-functional. Its trace on $f$ is the trace on the constant term $ct(f)$ with that middle operator and identity on all other factors.
* For every match of the transported $f$, the constant term is a finite sum of pure tensors. The matched value is the sum of the corresponding products of `CompositeMatch` values at $Q_0$ and ordinary characters on the other admissible blocks.

These hypotheses specify the identities used from descent. The proposition neither constructs endoscopic transfer nor asserts that arbitrary charts realize those hypotheses. In particular the middle product identity is an independent input. No induction on degree is used here.

## Conclusions

The middle chart satisfies its character identity. There is an involutive extension $A$ of $\pi$ by $\theta$ fixing every $(N,\chi)$-functional. Every test $f$ admits a `CompositeMatch Q α` value $z$, and every such value equals the twisted distribution of $A$ on $f$. This character property uniquely determines $A$ among extensions.

For **every** comparison isomorphism $b$ to the pulled back representation, the character identity for the operator recorded in $Q$ is equivalent both to
$$Q.\mathrm{extension}\, b = b A$$
and to preservation of $\omega$ by $b^{-1} Q.\mathrm{extension}\, b$. Thus a prescribed operator must pass an explicit normalization test.

For every transfer table over the given packet table and every nonzero sign in $\mathbb Z/2$, `CompositeMatch Q α` satisfies `IsBlockCharacterSource` with presentation universe that of $\pi$. The source is existential in the chart. One can record $b A b^{-1}$ as the extension without changing the embedding, the matching relation or the packet values. This last conclusion alone says nothing about the normalization of the initially recorded operator. Applying the resulting source to a cycle in a proper Levi still requires the block membership and other hypotheses of `GLCycleSourceStatement`.
