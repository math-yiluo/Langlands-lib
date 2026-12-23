# From the ordinary Hecke comparison to the component fibres

`CriticalFibreStatement` specializes `HeckeFibreStatement` to `G := J.stage g` for a simple datum of a compatible family system. The parameter is an arbitrary `φ : LinearParameters A N`, so the specialization applies in particular to the assembled seed of a critical row. The transfer on classes is that of `G.T`. All evaluations are at the same radius and class, `P.t φ` and `P.c φ`.

Assume a resolution of the simple family, the ordinary stabilization and a class expansion of its invariant form at the chosen radius by `G.invariant`. The hypotheses on the Levi system include ordinary normalization and trivial split height. The discrete input requires common norms, characters and fullness of the selections at all levels. Given the listed preliminary implications, there are expansions `C, R', C''` and a specialization for this transfer. The invariant expansion `C` at the given radius equals the one in the simple family.

## Regrouping at one level for each test

Fix the predicted forms `M`, the component forms `X` for the datum, the real scale `b` and the Weyl and elliptic fibres `T`. For each symmetric test assume there is an admissible level carrying it, with a matching family of tests, a spectral formula at the chosen radius and the following two regroupings.

* The weighted proper Levi remainder is the scaled, signed sum of regular Weyl contributions.
* The active weighted endoscopic sum, less the stable contribution of `g` and plus `M g`, is the scaled, signed sum of elliptic contributions.

These are hypotheses on the two individual expansions, including their signs, coefficients and common test. The endoscopic values in `T` already incorporate the translation by the distinguished element.

The result gives `FibreComparison.Grouped` for `TwistedBalance.distributions J φ M g`. Its two left sides are the invariant form minus the canonical discrete trace and the invariant form minus the stable remainder. Under `FibreComparison.Descends` one obtains `FibreComparison.Compared`, including the signed difference. The theorem does not establish the regroupings or descent. No vanishing of the proper contributions is assumed.

## Mathematical origin

This deduction connects the ordinary Hecke decomposition with the regrouping by components in the following sources.

* J. Arthur, *The Endoscopic Classification of Representations*, pp. 144–145, 151–152, 189–191 and 197–200, in particular (3.3.15), (3.4.13)–(3.4.14) and (4.5.2)–(4.5.4), `arthur-2013-endoscopic-classification`, SHA-256 `a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`.
* C. P. Mok, *Endoscopic classification of representations of quasi-split unitary groups*, v5, §4.3, pp. 92–94 and 97–98, pp. 121 and 129–130, (5.5.19)–(5.5.20), (5.6.32) and (5.7.2), `mok-1206-0882-v5`, SHA-256 `48be19203a9dc55ffc6df58f68e391490c8411afb0af6d72aa7edb8c5d6136df`.
