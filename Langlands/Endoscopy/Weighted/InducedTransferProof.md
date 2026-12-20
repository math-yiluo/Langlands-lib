# Proof of transfer on the finite descent family

For each common index, `Finset.le_sup` specializes the one bound to
the isogeny of that index. The uniqueness assertion of `pairedMatching`
identifies the parameter map in the destination evaluation with the one
in `InducedPair`, since both act by the prescribed toral map on
representatives.

Rewrite along this equality. The two ordinary comparisons at the index,
destination support and the source integral equation give the full
regular equation by `pairedTransfer`. This argument uses the same two
label fields at every index.

Package the two destination functions in `InducedPair.Values`. The
regular equations now have exactly the form needed in
`InducedPairsStatement`. Applying that input with the two equations for
the expansion terms gives the correspondence of the projected parameters,
the fixed center diagrams with corrected ratios, equality of the
weighted terms and equality of the two sums.
