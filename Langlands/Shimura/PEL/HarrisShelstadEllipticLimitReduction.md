# The elliptic limit step for the Harris group from Shelstad's limit formula

`harrisShelstadEllipticLimitReduction` proves
`HarrisShelstadEllipticLimitReductionStatement`: for every finite-dimensional
coefficient `ρ`, Shelstad's limit formula `HarrisShelstadEllipticLimitStatement`
(from `Langlands.Shimura.PEL.HarrisShelstadEllipticLimit`) implies
`HarrisStableOrbitalEllipticLimitStatement` (from
`Langlands.Shimura.PEL.HarrisPseudoCoefficientStableOrbitalReduction`). The latter
is the part of the second step of Kottwitz's proof of his Lemma 3.1 that he derives
from Shelstad's Lemma 2.9.3. This file proves the implication and does not prove
Shelstad's formula.

The elliptic limit statement says the following. If a test function \(f\) has
Kottwitz's stable orbital values at every regular semisimple point
(`HasRegularStableOrbitalValues`), then at every elliptic semisimple point
\(\gamma_0\) and for every choice of stable-class measures `M₀`,
\[
  \mathrm{SO}(\gamma_0, f) = e(\gamma_0)\,\operatorname{Tr}\xi(\gamma_0)/\operatorname{vol}_0 .
\]
Here \(\xi\) is the coefficient representation `D.coefficientRepresentation ρ`,
\(e(\gamma_0)\) is `compactFormSign D C γ₀` and \(\operatorname{vol}_0\) is the
total mass of `M₀.compactForm e₀`.

## Auxiliary results

- `compactFormSign_eq_one_of_isRegularSemisimple`: Kottwitz's sign is \(1\) at a
  regular semisimple point. The sign is \((-1)\) raised to a sum over the
  eigenvalues \(z\) with \(|z|^2\) equal to the multiplier of
  \(\lfloor m/2\rfloor (m - \lfloor m/2\rfloor)\), where \(m\) is the multiplicity
  of \(z\). At a regular point every \(m\) is \(1\), so every term vanishes.
- `compactFormSign_mul_self`: the sign squares to \(1\).
- `continuous_trace_coefficientRepresentation`: \(g \mapsto \operatorname{Tr}\xi(g)\)
  is continuous on the real points. The proof combines the continuity of each
  orbit map `ρ.continuous_act` with the continuity of the base change maps
  `AlgebraInvolution.continuous_pointsMap` and
  `AlgebraInvolution.continuous_towerPoints`. It writes the trace as a finite sum of
  coordinate functionals in a basis of \(\mathbb C \otimes_L W\), which are
  continuous for the module topology.

## Proof of the reduction

Let \(\chi\), \(\mu\), \(f\) and \(\gamma_0\), `e₀`, `M₀` be as in the elliptic
limit statement, with `HasRegularStableOrbitalValues D C ρ μ f`.

1. `exists_regular_elliptic_tendsto` (`Langlands.Shimura.PEL.HarrisRegularEllipticApproximation`)
   gives regular semisimple elliptic points \(\gamma_k \to \gamma_0\) with the
   multiplier of \(\gamma_0\).
2. For each \(k\), the proof chooses stable-class measures `M k` at \(\gamma_k\) from
   `harrisKottwitzStableClassMeasures` (`Langlands.Shimura.PEL.HarrisKottwitzStableClassEnumeration`).
3. `HasRegularStableOrbitalValues.nonEllipticVanishing` gives the hypothesis
   `HasRegularNonEllipticVanishing` of Shelstad's formula, which then gives
   \(\operatorname{vol}_k\,\mathrm{SO}(\gamma_k, f) \to e(\gamma_0)\operatorname{vol}_0\,\mathrm{SO}(\gamma_0, f)\).
4. The elliptic clause of `HasRegularStableOrbitalValues` at \(\gamma_k\) gives
   \(\mathrm{SO}(\gamma_k, f) = e(\gamma_k)\operatorname{Tr}\xi(\gamma_k)/\operatorname{vol}_k\),
   with \(e(\gamma_k) = 1\) by `compactFormSign_eq_one_of_isRegularSemisimple`. The
   volume is positive (`CompactFormMeasure.volume_pos`), so
   \(\operatorname{vol}_k\,\mathrm{SO}(\gamma_k, f) = \operatorname{Tr}\xi(\gamma_k)\).
5. By continuity of the trace, \(\operatorname{Tr}\xi(\gamma_k) \to \operatorname{Tr}\xi(\gamma_0)\).
   Uniqueness of limits gives
   \(\operatorname{Tr}\xi(\gamma_0) = e(\gamma_0)\operatorname{vol}_0\,\mathrm{SO}(\gamma_0, f)\).
   Multiplying by \(e(\gamma_0)\), with \(e(\gamma_0)^2 = 1\), and dividing by
   \(\operatorname{vol}_0 > 0\) gives the elliptic value.

The proof fixes the instance `Module.Finite ℚ A` by `D.finite_rat`, as both
statements do.

## Sources

- R. Kottwitz, *On the λ-adic representations associated to some simple Shimura
  varieties*, Invent. Math. 108 (1992), 653–665,
  `kottwitz-1992-lambda-adic-simple-shimura`. Lemma 3.1 and its proof, printed
  p. 659 (PDF p. 7): "The general case follows from Lemma 2.9.3 of [S]".
  [Original article](https://doi.org/10.1007/BF02100620)
- D. Shelstad, *Orbital integrals, endoscopic groups and L-indistinguishability
  for real groups*, Journées Automorphes, Publ. Math. Univ. Paris VII 15 (1983),
  `shelstad-1983-orbital-integrals-realgroups`. Lemma 2.9.3, printed p. 2.20
  (PDF p. 24).
  [Original article](https://sites.rutgers.edu/diana-shelstad/wp-content/uploads/sites/189/2019/11/shelstadorbintegendoslindist.pdf)
