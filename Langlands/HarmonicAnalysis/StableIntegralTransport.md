# Changes of variables for stabilized integrals

This module proves elementary properties of the stabilized integral `HasStableIntegral`
(module `HarmonicAnalysis/StableIntegral`). There, a function on a topological additive
group `X` has stabilized integral `z` if its integrals over all sufficiently large compact
open additive subgroups equal `z`.

## Results

- `HasStableIntegral.comp_continuousAddEquiv`: a measure-preserving additive
  homeomorphism that is a measurable embedding preserves the stabilized integral.
- `HasStableIntegral.comp_add_right`: for a translation-invariant measure, translation by
  an element of some compact open subgroup preserves the stabilized integral.
- `HasStableIntegral.of_support_subset`: an integrable function supported in a compact
  open subgroup has its integral as stabilized value.
- `exists_compact_openAddSubgroup_superset`: if every point lies in a compact open
  additive subgroup, so does every compact set.
- `HasStableIntegral.of_hasCompactSupport`: under the same assumption, an integrable
  function with compact support has its integral as stabilized value.

## Origin

These are the standard properties of the stabilized integral of Shahidi, *Fourier
transforms of intertwining operators and Plancherel measures for GL(n)* (1984), printed
page 78, after (1.1). They follow from the definition: change of variables in each
truncated integral, and the fact that the truncations of a compactly supported function
stop changing once the subgroup contains its support.
