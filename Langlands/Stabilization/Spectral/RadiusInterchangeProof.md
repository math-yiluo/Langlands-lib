# Proof of uniform convergence and Fourier interchange

`radiusInterchange` proves `RadiusInterchangeStatement`. It first transfers the given counted spectra with `characterSpectrum`. The normalizing character is trivial on the norm-one subgroup. The central lift acts trivially on the normalized actions by `Datum.action_lift` and `inducedSlice`. The levels give distinct labels by extension by zero (`distinctLabels_of_zero_extension`), so `traceable_and_labelTraceBound` supplies integrability and summability of the trace integrals in absolute value.

## The restricted level

`invariantSupport` asks that the level family satisfy `IsRestrictedLevel`. The private lemma `AdelicLevels.isRestrictedLevel` of this module shows this for every `AdelicLevels`. Compactness at each finite place and the eventual membership of every adelic point are fields of `AdelicLevels`. For uniform integrality, take the subgroup `CanonicalSelectedTrace.outside L ∅`. It is compact by `compact_outside`, and so is its image in the finite adelic points. An element of the level at a finite place $v$, inserted at $v$ with trivial components elsewhere, lies in this subgroup and is recovered from its finite part. So every local level lies in the local image of that compact set, and `isUniformlyIntegral_of_le_finiteLocalImage` gives uniform integrality.

## The estimate before integration

For a single action use `CountedDiscreteSpectrum.rows` at a compact finite level fixing the test on the left. Take the row weights $q_{ji}$ and auxiliary test $g$ from `EllipticRows.comparison`. The comparison bounds the absolute diagonal entry of the original compression by $q_{ji}$ times that of the auxiliary one. At every frequency the auxiliary operator is bounded by the $L^1$ norm of the normalized test at frequency zero. Indeed the phase has modulus one, the action and the twist are isometric, and orthogonal projection is contractive. The trace is the sum of the diagonal entries in this spectral basis (`operatorTraceBasis`, with trace-class membership from `EllipticRows.traceNormEstimate`). This gives the majorant
$$
\left(\sum_i q_{ji}\right)\|B.\mathrm{test}(g,0)\|_1,
$$
which does not depend on the frequency. The sums of row weights are summable over $j$. Add the main majorant to the finitely many proper majorants multiplied by the absolute values of their coefficients. This gives a single summable bound on the full label set.

## Restriction and integration

The generators come from `heightSupport`. Injectivity of `heckeLabel` transports the bounds to the pairs satisfying the two invariance equations, the fixed height condition and the chosen radius. The majorant implies absolute convergence at every frequency and, by `tendstoUniformly_tsum`, uniform convergence of the finite sums. Its support is countable, and outside that support each summand vanishes at every frequency. Restricting to this support allows `SelectedFourier.exchange` to apply. It gives integrability of the sum and the sum of the integrals. The same argument with a phase of modulus one, with the integrability from `integrable_coefficient`, gives the coefficient formula at arbitrary height.

At zero, `invariantSupport` and `heightSupport` restrict `atRadius` to the admissible labels. The hypotheses of `invariantSupport` on $\theta$ come from `geometricSelection` and from the assumptions on the level outside $V$. The bijection from the chosen pairs onto those labels at the given radius identifies the sum of their integrals with this restricted `atRadius`, hence with the original one.
