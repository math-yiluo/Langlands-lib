# Infinitesimal slices of the projected adelic trace

The expansion in Arthur, *A stable trace formula I*, §3, (3.6) is indexed by
adelic representations. In *A stable trace formula III*, §4, p. 44, the
terms at a fixed radius are grouped by infinitesimal character. This module
lifts the grouping in `DiscretePowers.slice` from discrete levels to the
whole space `AdelicDiscrete.Tests` of projected tuples.

For a set `r` of tagged unitary classes, `selectedValue` sums the ordinary
discrete coefficients times the characters on the intersection of `r` with
the support at radius `t`. On an extended finite-level test satisfying the
estimates it agrees with the restricted central projection by
`DiscretePowers.selected_expansion`. The section used to evaluate each
character is the one used for the unrestricted distribution.

`selectedForm` proves linearity assuming estimates on the refinements of
one level. To add two tuples, choose a common refinement realizing both,
apply the character expansion on the restricted index set to both tests
and their sum, then use `DiscreteSystem.Level.value_add` term by term and
uniqueness of the sum. The scalar identity uses `value_smul` in the same
way with one tuple.

Given maps `c` from the canonical infinitesimal characters of the components
to a common parameter space, `ordinarySlice` selects the fibre at one
parameter. `ordinarySlice_extend` gives the finite-level formula.
`hasSum_ordinarySlice` realizes an arbitrary tuple at a sufficiently large
level and applies `DiscretePowers.hasSum_slice`. This proves pointwise
summation to the ordinary adelic distribution. `ordinarySlice_eq_zero`
uses emptiness of the restricted support when no label can occur. The
maps `c` are parameters. Identification with Weyl orbits and compatibility
with transfer require additional information about them.
