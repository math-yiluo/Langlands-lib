# Constructibility from local freeness of the integral limit

`ambientBounded_of_integralLocallyFree` turns local finite freeness of
`integralLimit` into bounded constructibility of `ambientRealization`.
This is the degree-zero construction underlying Definitions 6.8.6 and 6.8.8
in Bhatt–Scholze, [*The pro-étale topology for schemes*, §6.8](https://arxiv.org/pdf/1309.1198v2#page=60).

On the pro-étale cover witnessing local freeness, the pullback comparison
identifies rationalization with scalar extension on each chart. Scalar
extension is additive and carries the regular integral module to the
regular rational module, so it preserves each finite free chart.
Local freeness also gives flatness of the integral limit.
`ambientRealizationIsoOfIntegralLocallyFree` uses this flatness to identify
the derived scalar extension in degree zero with ordinary scalar extension
placed in degree zero. The rational module is constructible by the
one-stratum stratification, so the resulting complex is bounded constructible.
