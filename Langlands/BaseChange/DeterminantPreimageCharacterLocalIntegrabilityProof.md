# Local integrability of characters of determinant preimages

The theorem `Langlands.BaseChange.determinantPreimageCharacterLocalIntegrability.{u, uV}`
proves `Langlands.BaseChange.DeterminantPreimageCharacterLocalIntegrabilityStatement.{u, uV}`.
The field belongs to `Type u` and the representation space to `Type uV`, independently.
For every characteristic-zero nonarchimedean local field \(F\), every \(n \in \mathbb{N}\)
including zero, and every open finite-index subgroup \(N \le F^\times\), it applies to
each irreducible admissible complex representation of \(G_N = \det^{-1}(N)\).
It gives a locally integrable function on \(G_N\) representing the character for
every Haar measure and locally constant near each element regular semisimple in
\(\mathrm{GL}_n(F)\).

## Proof

The theorem applies `determinantPreimageCharacterFromLie.{u, uV}` (module
`Langlands.BaseChange.SubgroupCharacter.DeterminantPreimageCharacterReduction`) to two
Lie-algebra theorems:

- subgroup Fourier regularity, `Langlands.HarmonicAnalysis.lieAlgebraSubgroupFourierRegularity.{u, u}`
  of `LieAlgebraSubgroupFourierRegularityStatement.{u, u}` (module
  `Langlands.HarmonicAnalysis.UnitConjugation.SubgroupFourierRegularityProof`);
- subgroup conic finiteness,
  `Langlands.HarmonicAnalysis.localAlgebraSubgroupCharacteristicConicFiniteness.{u, u}` of
  `LocalAlgebraSubgroupCharacteristicConicFinitenessStatement.{u, u}` (module
  `Langlands.HarmonicAnalysis.UnitConjugation.SubgroupCharacteristicConicFinitenessProof`).

In both inputs the semisimple algebra belongs to the field universe. The reduction
uses semisimple descent to obtain local character densities at the semisimple points
of \(G_N\). Every conjugacy class in \(G_N\) has a semisimple element in its closure,
so those local densities yield a function representing the character on all of \(G_N\).
The character values on the open regular semisimple set give a representative that
is locally constant there.

The reduction uses the local summability argument of Harish-Chandra, *Admissible
invariant distributions on reductive p-adic groups* (1999), Theorem 16.3 and §18,
and the semisimple descent method of Clozel, *Characters of non-connected, reductive
p-adic groups* (1987), §3, with conjugation by \(G_N\).
[Harish-Chandra, Theorem 16.3 and §18](https://doi.org/10.1090/ulect/016),
[Clozel, §3](https://doi.org/10.4153/CJM-1987-008-3)
