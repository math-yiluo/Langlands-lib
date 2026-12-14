# Separating the local group factor

`ProductTraceAction` records a strongly continuous isometric action of a group
identified with a product, and a bounded operator intertwining the first factor
with its twist. The inverse of the twisting automorphism is continuous.

`ProductTraceAction.projected` treats a family of compactly supported continuous
tests whose pullbacks are products of a variable Schwartz–Bruhat function on
the first group and a common function on the second. Assume the integrated
operators composed with the twist all have finite rank. Then the family admits
`ProjectedAction` data for the first group with any given Haar measure.

This is a consequence of the product integration formulas in
`Langlands.TraceFormula.MultiPlace.ProductIntegration`. Choose the second Haar
measure to match the global measure exactly. Restrict the representation to
each factor. The integrated second action commutes with the first by commutation
of the two subgroups, so composing it with the original twist gives the required
intertwiner. Transport of integrals and the product formula identify the family
with the first action integrated against the local tests and composed with this
fixed intertwiner.
