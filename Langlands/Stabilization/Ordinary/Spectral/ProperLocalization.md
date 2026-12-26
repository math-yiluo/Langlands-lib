# Localizing the proper part of the unitary distribution

Arthur, *A stable trace formula I*, §3, pp. 45–46, (3.11)–(3.12),
and §10, pp. 144–146, Proposition 10.7, compare the unitary term
with its discrete part. Here the ordinary proper contribution is
written as an integral over the sum of the proper inducing measures.
The module also gives a sufficient condition on the ordinary test
transforms for recovering a proper transpose from its integrals.

## Separation by a family of tests

For a measure $\mu$ and test values $v_f(x)$, `TestLocalization`
specifies a sequence of tests $f_i$ whose nonvanishing sets cover
almost every point, and a generating $\pi$-system of measurable
sets. For each generator $s$ and each $i$, the function
$1_s v_{f_i}$ must be an almost everywhere limit of test values
whose absolute values are bounded by a constant times a fixed
finite sum of absolute test values. The bound can depend on $s,i$.

Suppose $a v_f$ and $b v_f$ are integrable for every test and have
equal integrals. The finite bound gives an integrable majorant after
multiplication by either coefficient. Dominated convergence first
gives equality of the set integrals for each $f_i$ on the generating
sets. For complements use equality on the whole space and subtract
the smaller integral. For countable disjoint unions sum the set
integrals. The $\pi$-system induction gives equality on every
measurable set. Thus $a v_{f_i}=b v_{f_i}$ almost everywhere for
each $i$. Countability and the covering condition give $a=b$
almost everywhere in `TestLocalization.separate`.

## Ordinary inducing measures

For a `UnitaryExpansion` let $N$ be the ambient Levi. `properμ`
is the measure
$$
\sum_{M<N}\frac{|W_0^M|}{|W_0^N|}
    \sum_{\rho\in P.\mathrm{disc}(M)}
       (\mathrm{branch}_{M,\rho})_*\,d\xi .
$$
`integrable_proper` restricts the given integrability to this
summand of the full measure. `induced_integral` uses finite
additivity over these measures, the conversion of the measure weight
to the complex Weyl ratio and the ordinary trace formula for the
self weighted character. Its integral is exactly `E.induced f`.

The intertwining comparison in `E` supplies generic Weyl restriction.
On the self axis it gives `finite_at_disc`, since the chosen branch
there equals the discrete class almost everywhere. On each proper
axis `proper_avoids` applies `ContinuousInduction.avoids_diagonal`
with zero weights, which needs only the indexing by Weyl cosets.
Nontriviality of the relative twist group gives null singletons by
the Haar parameterization. Measurability of the discrete set allows
passage to the pushforward. Consequently the integrable coefficient
in `induced_integral` can be replaced by `difference`, the full
ordinary coefficient minus its discrete diagonal.

`recover` starts with an integrable proper transpose on the same
inducing families whose trace pairings equal `E.induced`. Under the
test localization hypothesis it agrees with `difference` almost
everywhere. The local models and finite-profile bounds on the
proper Levis give continuous ordinary inducing weights.
`ContinuousInduction.recover_proper` then gives equality at every
target, assuming generic Weyl covariance for the proposed weights.
The existence of the approximating tests and a continuous inducing
description of the endoscopic distribution are separate inputs.
