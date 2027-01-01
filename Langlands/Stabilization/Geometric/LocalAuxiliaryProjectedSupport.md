# Support of the supplementary row on a height section

James Arthur, *A stable trace formula III. Proof of the main theorems*,
§3, pp. 36–38, uses compact support of the modified supplementary
distributions in constructing the function of (3.9). When tests have a
fixed central character, the compact test entering a regular value varies
with the height of its argument. This module reduces the bound on a height
section to bounds for individual compact tests.

`AuxiliaryHeight.regularFibre H p` consists of the points of the auxiliary
group with the same parameter as the regular index `p`. The parameter
is computed on the group below the auxiliary extension. By Jordan
decomposition, equality of parameters there reduces to geometric
conjugacy of semisimple parts. Multiplying by a central element preserves
that conjugacy and carries the semisimple parts to their translates.
Thus `translate_parameter` preserves equality of parameters. Applied with
the projection of an inverse lift, it gives `back_fibre`, which transports
the fibre over a translate of `p` back into the fibre over `p`.

`AuxiliaryProjection.CompactRow` specifies a family `U` on stable
geometric arguments with values in distributions on compact tests. It
requires a translation-invariant regular domain, covariance with the
ratio of the two central characters, and support modulo the lifted centre
for each fixed compact input. Its computation law identifies the modified
regular row `m.Shat` with evaluation of `U` on the projected height slice.
`CompactRow.translates` uses `AuxiliaryProjection.regular_data` to cancel
the source character, leaving the inverse auxiliary character.

For `CompactRow.bounded`, assume the map of lifts onto the source subgroup
is surjective, the subgroup below the extension is central, and the full
height and compact fibre conditions hold. Let the source test be supported
in the saturation of a compact set `K`. A nonzero modified value forces
the corresponding slice to be nonzero, hence to meet the support at
some `u v` with `u` in the source subgroup and `v ∈ K`. Choose a lift
mapping to `u⁻¹`. The shifted index still gives a nonzero value, and its
projected height is the height of `v`. The fixed-input bound at this
height yields a point of the shifted fibre in the saturation of a compact
set. Transport it back by `back_fibre`. Only finitely many heights occur
on `K`, so a single finite union of compact sets suffices for the test.
`FullCentre.compact_parameters` then bounds the parameters on the given
height section, as required by `FullCentre.BoundedOver`.

The height hypothesis for `bounded` is `H.HeightComparison D`.
For each projected height meeting the compact set, finitely many
full height fibres modulo the kernel suffice in `compact_parameters`.
