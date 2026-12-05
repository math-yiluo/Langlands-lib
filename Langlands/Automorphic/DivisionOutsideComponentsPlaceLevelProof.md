# A uniform level at one place for the summands of `L²([G'])`

In the module `Langlands.Automorphic.DivisionOutsideComponentsPlaceLevelProof`,
the theorem `Langlands.Automorphic.DivisionHeckeClass.divisionOutsideComponentsPlaceLevel`
proves `DivisionOutsideComponentsPlaceLevelStatement`. For every `v ∈ Ω`,
there is one open subgroup of `G'(E_v)` that fixes a nonzero vector in
each irreducible summand with the prescribed spherical Hecke characters
away from `Ω` and the prescribed archimedean component. The hypotheses
and Library notation are given with the statement.
[Statement](DivisionOutsideComponentsPlaceLevelStatement.md)

## Lean proof

The proof applies `divisionOutsideComponentsPlaceLevelReduction` to three theorems.

- `divisionMemberGammaExists` gives nonzero rational gamma factors from the
  local functional equation of Godement–Jacquet, Theorem 3.3.
  [Existence proof](DivisionMemberGammaExistsProof.md)
- `divisionMemberGammaLevel` gives a lower bound for the orders at zero
  at each place in `Ω`, and gives an open subgroup from an upper bound
  on the order at a fixed place. It uses the division and split local
  level estimates, related to DKV B.1.d and Jacquet–Piatetski-Shapiro–Shalika §5.1.
  [Level proof](DivisionMemberGammaLevelProof.md)
- `divisionOutsideComponentsGammaComparison` uses the global zeta
  functional equation to compare the products of gamma factors over `Ω`
  for two qualifying summands. The products agree up to a nonzero scalar
  when evaluated at `q_w^(-t)` in each place for sufficiently large real `t`.
  [Comparison proof](DivisionOutsideComponentsGammaComparisonProof.md)

The reduction uses the full local group if there are no qualifying summands.
Otherwise it fixes a reference summand and takes orders at zero in the
product comparison. For a prime dividing the residue cardinality at `v`,
the resulting weighted sum of order differences vanishes. The weight
at `v` is positive and all weights are nonnegative, so the lower bounds
at the other places give a uniform upper bound at `v`. The local level
theorem turns that bound into the required subgroup.
[Reduction proof](DivisionOutsideComponentsPlaceLevelReduction.md)

The theorem depends on `propext`, `Classical.choice`, and `Quot.sound`.

## Source

P. Deligne, D. Kazhdan, and M.-F. Vignéras, *Représentations des algèbres
centrales simples p-adiques*, in *Représentations des groupes réductifs
sur un corps local*, Hermann, 1984, B.1.e, Corollary, printed p. 81.
The reduction page describes the relation between the gamma-factor
order argument in Lean and the conductor argument in the source.
