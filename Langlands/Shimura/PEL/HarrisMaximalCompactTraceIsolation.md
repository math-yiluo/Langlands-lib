# Harris trace isolation from full-group realization at a maximal compact

Clozel–Delorme's invariant Paley–Wiener theorem prescribes traces using
functions finite under translations by a maximal compact of the real
group. `HarrisMaximalCompactTraceRealizationStatement` formulates the
corresponding full-group realization input for a given compact subgroup.
It prescribes an equivalence-invariant profile of finite support on the
fixed-character tempered spectrum. Its sums on the stipulated proper
families must vanish at every imaginary parameter. The witness is a
smooth compactly supported function with finite left orbit span for that
compact, and its traces use the original Harris actions and the product
Haar measure from the split-centre decomposition.

`HarrisMaximalCompactTraceIsolationSpectralInputs` supplies this realization
at a maximal compact for each central character and norm-one Haar measure.
It supplies `HarrisProperInductionDisjointnessStatement` for the same
proper families. These realization and disjointness inputs are hypotheses
of `HarrisMaximalCompactTraceIsolationReductionStatement`.

The proof chooses a maximal compact \(K\) of the entire real group with
\(K\cap\ker\nu=K_0\) by `harrisFullGroupMaximalCompact`. The inclusion
\(K_0\subseteq K\) gives the finite left orbit span for \(K_0\). The function,
measure and operator witnesses then give the realization required by
`harrisFullGroupTraceIsolationReduction`. That reduction uses the weighted
split-centre average and the disjointness of the supplied proper families.

The source for the real spectral inputs is Clozel–Delorme 1990, §5.1,
Théorème 1′, pp. 211–212, and §5.2, Proposition 4 and its Corollaire,
pp. 212–213. See
[Le théorème de Paley–Wiener invariant pour les groupes de Lie réductifs. II](https://www.numdam.org/articles/10.24033/asens.1602/).
