# Coherence detected by closed analytic direct image

`ComplexAnalyticClosedCoherenceStatement` concerns a closed immersion \(i:X\hookrightarrow Y\) of schemes over \(\mathbb C\). If the holomorphic structure sheaf on \(X(\mathbb C)\) is coherent, a holomorphic module \(F\) on \(X(\mathbb C)\) is coherent whenever its analytic direct image \(i_*F\) is coherent.

The Lean proof `complexAnalyticClosedCoherence` uses the full faithfulness of the closed analytic direct image to identify \(i^*i_*F\) with \(F\) by the counit. Coherence of \(i_*F\) gives finite presentation by [Stacks Tag 01BW](https://stacks.math.columbia.edu/tag/01BW), and pullback preserves finite presentation by [Stacks Tag 01BQ](https://stacks.math.columbia.edu/tag/01BQ). The tensor product of \(i^*i_*F\) with the coherent scalar unit is coherent by [Stacks Tag 01CE](https://stacks.math.columbia.edu/tag/01CE). Composing the right unitor with the counit transports this coherence to \(F\).

This implication supplies coherence on the hyperplane in the proof of Serre's Lemma 8, where the kernel and cokernel of multiplication by a hyperplane equation are regarded as modules on that hyperplane. [Serre, *Géométrie algébrique et géométrie analytique*, no. 16, Lemma 8](https://www.numdam.org/item/AIF_1956__6__1_0/).
