# Compact periods of smoothing on a left quotient

Let $A$ be a locally compact Polish group with Haar measure, $\Delta$ a closed subgroup with a right invariant measure and a compatible quotient measure, and $j:N\to A$ a closed embedding of topological groups. Suppose the discrete subgroup $\Lambda\subset N$ maps into $\Delta$ and $\Lambda\backslash N$ is compact. For $f\in C_c(A)$ and $v\in L^2(\Delta\backslash A)$, `quotientConvolutionPeriod` at $x$ integrates

$$
  \int_A f(a)v(\Delta j(n)xa)\,da
$$

over the compact quotient. Multiplying $n$ on the left by a lattice element leaves the integral unchanged. `continuous_quotientConvolutionPeriod` proves continuity in $v$ for any finite measure on the compact quotient when $j$ is continuous. The continuous family of kernel vectors supplied by `quotientConvolutionKernel` gives joint continuity before descent. The open quotient map gives continuity after descent, so integration is continuous by `compactContinuousIntegralCLM`.

`quotientConvolutionPeriod_zero` uses the quotient measure from a left and inversion invariant measure $dn$ finite on compact sets. The hypothesis is that $\int_N f(a j(n)b)\,dn=0$ for every $a,b\in A$. This is a global criterion for the radical periods appearing in cuspidality of a smoothing on a central cover.

The proof of `convolutionPeriod_zero_of_closedEmbedding` adapts the folding argument of `GroupSchemeCuspidalImageProof` to the embedding $j$, allowing the two groups to have different universe levels. For continuous invariant input, fold the ambient integral over $j(\Lambda)\backslash A$. Compact lifts of the radical quotient and compact support of $f$ bound the support of the resulting kernel on the product. After interchanging integrals, inversion of the lattice index unfolds the radical integral, which vanishes by the translated integral hypothesis and invariance under inversion. To extend to all vectors, `quotientConvolution_toLp` unfolds against the translated conjugate test in `integrable_compact_quotient_unfolding` to justify replacing the chosen representative by a continuous one at any fixed $x$. Continuous representatives are dense, and continuity of the period finishes the argument.
