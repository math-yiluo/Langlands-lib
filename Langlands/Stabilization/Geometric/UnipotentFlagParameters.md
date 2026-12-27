# Stable labels and positions in the sum over flags

This reindexes the flag side of the rearrangement in James Arthur,
*A stable trace formula I*, §10, pp. 139–140, using the stable terms of
§7, (7.3)–(7.4). It applies the residual part of the Levi parametrization
inside each ambient endoscopic group.

For a residual parameter the Levi datum field is empty. Thus equality
of Levi indices identifies the positions, and `residual_ext` recovers
the parameter from that index and the stable label coordinate. Its label
and orders are those of the corresponding unrestricted index.

`FlagPosition` records an ambient proper datum and a Levi in the
corresponding auxiliary group, or a Levi in the original group for the
distinguished term. `flagParameters` takes the dependent sum of the
residual equivalences over the proper data and adds the corresponding
equivalence for the distinguished term, retaining its quasi-split
condition. `flag_ext` first identifies the ambient datum by cases and
then uses residual extensionality within that group.

The remaining formulas identify the source label, Weyl orders and group
weight after this change of indices. The orders come from the Levi and
its ambient group. A proper flag carries its ambient auxiliary weight and
a distinguished flag has weight one. These identities apply before any
nonvanishing condition on the coefficients.
