# Proof of pinned separation

The theorem `pinnedSeparation` proves `PinnedSeparationStatement`.

Combine the assumed `LeviHeightActionStatement` with `inducedRealization`,
`inducedTransfer` and `standardTerms` to obtain the `ProperInputs`. The
twist of a representation by the unit character equals the original
representation by evaluation. Since the character of `Pinned.datum` is
trivial, transfer the counted spectra of the canonical and induced actions
along these equalities and apply `countedSeparation` to `Pinned.datum`
with `Pinned.slice`.

`Datum.splitTest_zero` and `Pinned.determinant` (the central determinant
equals $2$) give the test $f/2$ at height zero. Replacing the family of
tests by this equal family before choosing integrability witnesses gives
the same operators throughout. The absolute sum over pairs at each radius
follows directly. At each label `canonicalLabel` reduces to that label,
because the character is trivial. The height space `Pinned.Heights` is
zero-dimensional, so its volume is the Dirac mass at zero
(`volume_euclideanSpace_eq_dirac`). Hence `coefficient_zero` identifies the
coefficient with the trace of `piDisc` at zero, and the integral of
`mwSum` over heights is its value at zero; the proper sum is evaluated with
the ambient transfer and standard operators supplied by
`countedSeparation`. The proper trace-class assertions are unchanged.
Finally `SelectedFourier.shift_one` removes the unit shift of the test in
the canonical integrated action. The measure of `Pinned.slice` is by
definition adelic Haar measure, and the unitary of `Pinned.datum` is by
definition `Pinned.twist`.
