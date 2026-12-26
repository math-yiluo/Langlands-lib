# Twisted comparison at a parameter from canonical discrete trace class

`HeckeCanonicalStatement` connects the spectral identity on pairs with the stabilization formula at a fixed radius and its specialization to a parameter. The comparison is the one for a twisted ambient group in Arthur, *The Endoscopic Classification of Representations*, §3.2 (3.2.3) and Hypothesis 3.2.1, pp. 134–137, and §3.3, Corollary 3.3.2 and the expansion following it, pp. 144–145. For the quadratic case see Mok, arXiv:1206.0882v5, §4.2, Hypothesis 4.2.1, pp. 88–90, and §4.3, (4.3.9)–(4.3.14), pp. 92–94.

## Scope

The spectral input is `B.SpectralIdentity d`, the formulation on pairs of Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, X.8.1 (2), p. 1241. The discrete model realizes the spectrum at zero height. The comparison uses X.5.1, pp. 1204–1206, and X.5.8–9. The statement assumes the transferred comparison, realization, displayed expansion, shell support and convolution statements. `HeckeCanonical.laws` assembles the remaining general results for `HeckeHypothesis`, including the coefficient comparison and the Whittaker product formula.

The hypotheses on the models and tests are those of [HeckeTransferred](HeckeTransferred.md). In particular the chart has trivial Hecke central subgroup, common twist, infinite compact and outside levels, with preservation of the compact and continuous action on the finite factor. Inversion on the canonical split centre is explicit. `Alignment` controls ramification, the target Satake data of the transfer rows and the central action. One needs the ordinary diagram inputs, an admissible system for the exhaustive twisted family, orbital charts, the Artin product, the spectral inputs on the family and preservation of the imaginary size.

## Estimates for every display

The analytic assumption `M.family.HasCanonicalTraces` is ordinary discrete trace class on the group and each proper inducing Levi. The lemma `bounds` proves both absolute trace estimates on **every** display under this assumption. It uses the following facts.

1. The compactness and restricted product conditions come from the adelic levels. The labels have their outside characters extended by zero, so `distinctLabels_of_zero_extension` applies.
2. The canonical trace criterion gives a counted discrete spectrum on the ambient group. `InducingParabolic.inducingTrace` gives one on each normalized inducing space from the corresponding Levi hypothesis. Equality of the model dimensions transports the counts to the common smooth structure. `characterSpectrum` transfers them through the normalizing character.
3. The geometric twist preserves the canonical subgroup. The lift acts trivially in the normalized inducing actions by `inducedSlice`. Thus `trace_estimates_of_countedSpectrum` applies to the compact test and the full set of displayed labels. The trace norm bounds imply integrability and summability of the absolute scalar traces, separately for the main term and each proper term.

This argument makes no inference about separate traces from cancellation in the combined trace.

## Specialization

The conclusion gives the triviality of the height space, the transferred coefficients and distributions, the trace and transfer comparisons and agreement of the weights. It gives one test equivalence, radius forms $I_t$ and level expansions $R_t$ with the test evaluations of `HeckeHypothesis.Evaluation`. Each $I_t$ agrees with the spectral shell and the selected trace on each display. Grouping its entries by family recovers $R_t$. Stabilization holds for all nonnegative radii.

For each `HeckeParameter` $\Phi$, `specialize` uses `heckeCorollary` to choose class expansions and the stable expansions on the endoscopic groups. They give the identity for arbitrary matching tests and the finite comparison at each level. At $(t(\psi),c(\psi))$ the lemma applies `heckeSplit` on each display to obtain `OnDisplay`. The invariant component is the sum of the main traces plus the weighted proper contribution. Both the main sum and each individual proper sum converge absolutely.

Two further implications have distinct hypotheses, as in [HeckeParameterSplit](HeckeParameterSplit.md) and [HeckeCorollary](HeckeCorollary.md).

* If $\Phi$ separates blocks and the selected discrete spectrum satisfies `DiscreteBlocks` on this display, a parameter with block count different from one has zero main sum. Its proper remainder alone equals the parameter contribution and the finite matching sum. Multiplicities count in the block count.
* The single-family conclusion requires `Classifies` and automorphic support at each nonnegative radius. It uses the general linear parameter classification and uniqueness behind Arthur, Theorems 1.3.2–1.3.3, pp. 22–23. Neither hypothesis enters the preceding main and proper decomposition.
