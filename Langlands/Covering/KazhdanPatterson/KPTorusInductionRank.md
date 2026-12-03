# The torus representation of a genuine principal series

This module computes the dimension of the representation of the covered
diagonal torus from which a genuine principal series is induced. Let
\(\widetilde H\) be the preimage of the diagonal torus of
\(\mathrm{GL}_r(F)\) in the cover defined by a central cocycle `σ` with
values in \(\mu_n(F)\), and let \(\Omega\) be a maximal commutative
subgroup of \(\widetilde H\). Kazhdan and Patterson, *Metaplectic
forms*, §I.1, printed p. 57 (PDF p. 24), take \(\widetilde H_*\supseteq
\widetilde H_n\widetilde Z\) maximal abelian and induce a character
\(\omega'\) of it to \(\widetilde H\); the proof of their Lemma I.3.2,
printed p. 75 (PDF p. 42), uses that this induced representation has
dimension \(\mathrm{Card}(\widetilde H_*\backslash\widetilde H)\). The
module proves that fact for the representation `genuineTorusInduction`
of the module `Langlands.Covering.KazhdanPatterson.GenuinePrincipalSeries`,
whose underlying space is `Induction.SmoothFunctions Ω
(characterRepresentation ω)`.

## Centrality of the power subgroup

`singletons_levi_commute` records that the diagonal Levi
`(BlockShape.singletons r).Levi F` is commutative: every element is
`BlockShape.singletonLevi F` of its family of \(1\times1\)
determinants, and `singletonLevi` is a homomorphism from a commutative
group.

`coveredLeviPowerSubgroup_singletons_le_center` proves that the subgroup
`coveredLeviPowerSubgroup (BlockShape.singletons r) n σ` of
\(\widetilde H\) lies in the centre of \(\widetilde H\). That subgroup,
defined in `Langlands.Covering.KazhdanPatterson.CoveredLeviPowerIndex`,
is the preimage of the block matrices whose block determinants are
\(n\)-th powers; for the diagonal torus these are the diagonal matrices
whose diagonal entries are \(n\)-th powers. For such an \(x\) the proof
chooses \(a_i\) with \(a_i^n\) the \(i\)-th diagonal entry, lets
\(h\) be the diagonal matrix with entries \(a_i\) and lifts it to
\(y\) in the cover, so that \(x\,(y^n)^{-1}\) lies in the kernel of the
projection and is central (`σ.ker_projection_le_center`). For
\(z\in\widetilde H\), the elements \(zyz^{-1}\) and \(y\) have the same
projection because the diagonal Levi is commutative; the kernel of the
projection is central and killed by \(n\)
(`σ.ker_projection_pow`), so the Library's
`pow_eq_of_map_eq_of_central_kernel` gives \((zyz^{-1})^n=y^n\). Hence
\(z\) commutes with \(y^n\) and with \(x(y^n)^{-1}\), so with \(x\).

## Finite index, openness and dimension

Since a maximal commutative subgroup contains the centre
(`GroupTheory.IsMaximalCommutative.center_le`),
`coveredLeviPowerSubgroup_le_of_isMaximalCommutative` gives
\(\Omega\supseteq\) `coveredLeviPowerSubgroup`. The Library's
`finiteIndex_of_coveredLeviPowerSubgroup_le` and
`isOpen_of_coveredLeviPowerSubgroup_le` (module
`Langlands.Covering.KazhdanPatterson.CoveredLeviCoinduction`), for
\((n:F)\ne0\), then give:

- `finiteIndex_of_isMaximalCommutative`: \(\Omega\) has finite index
  in \(\widetilde H\);
- `isOpen_of_isMaximalCommutative`: \(\Omega\) is open in
  \(\widetilde H\) for the topology `D.topology` of a local splitting
  `D`.

Under the same hypothesis \((n:F)\ne0\),
`rank_smoothFunctions_of_isMaximalCommutative` gives the following equality
for a character `ω : Ω →* ℂˣ` continuous for `D.topology`.

```
Module.rank ℂ (Induction.SmoothFunctions Ω (characterRepresentation ω)) = Ω.index.
```

Proof. A continuous complex character has open kernel
(`isOpen_ker_of_continuous_complex_character`, which uses the
nonarchimedean topology of the cover, `D.nonarchimedeanGroup`), so the
one-dimensional representation `characterRepresentation ω` is smooth.
Because \(\Omega\) is open of finite index and the inducing character is smooth,
`BushnellKutzko.isSmooth_coind_of_finiteIndex` shows that every
function in the algebraic coinduction `Representation.coind Ω.subtype
(characterRepresentation ω)` is smooth, so the smooth functions are the
whole coinduced space. `BushnellKutzko.finrank_coind_of_finiteIndex`
gives that space dimension `Ω.index` times the dimension \(1\) of the
character.
