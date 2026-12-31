# Finite-place orbital sums on mixed products

At a finite set `S` of finite places of a number field, require the radicand
`d` to remain nonsquare. Fix the local transfer normalizations `N` of
`MixedProductTransfer`. `Quotients N` chooses at each place a non-norm and
compatible orbit quotient measures as in `FinitePlaceOrbits`. These choices
exist by `quotients_nonempty`. For any finite-coordinate window `W`, the
imaginary coordinate of a regular global sample stays nonzero in every
completion by injectivity. Thus `finiteOrbital` can evaluate the two-class
orbital sum at every such localization.

`Sheets d W` lets each place and sample use the ordinary presentation, a
root-cover point or an auxiliary lift, with projection and character data
as in `FiniteSheets.Sheet`. There is no continuity condition on this choice.
`finiteRead` multiplies the selected target values and `finiteOrbital`
multiplies the corresponding source sums. Applying the local comparison
at each place and distributing the product shows that both introduce the
same unit `sheetWeight` relative to evaluation on the ordinary torus.
This includes the empty set of finite places.

Take distinct real places indexed by a finite type `I`, with nonsquare
radicands, and use the real scales, measures and regular transfers of
`MixedProductImage`. `OrbitalAgreement` compares two independent finite
linear combinations. The source uses `finiteOrbital` times the product of
real regular transfers, the target uses `finiteRead` times real evaluation.
`cancel_rows` distributes scalar multiplication through each finite sum and
cancels a common nonzero factor pointwise. Applying it to `sheetWeight`
proves `orbitalAgreement_iff`, equivalence with ordinary regular agreement.

For `I` nonempty, globally nonsquare `d`, an open `W`, and Borel Haar group
measures at the real places, `orbitalAgreement_iff_value` applies the
interpolation theorem `regularAgreement_iff_value`. It gives equivalence
with ordinary transferred equality on **all** local tuples in the window,
including singular components. No singular lift is needed.

`Conorms.matchesTranslates_orbital` assumes the uniform orbital decompositions
of `MixedProductConorm` for fixed global tests. In particular, the singular
coefficients obey `CalibratedOrbits` and, for each linked pair and orbital
datum, the decomposition coefficients work at every translate. If orbital
agreement holds for the corresponding finite sums at each translate, the
quotient and lift choices used to check it may vary with that translate.
Reducing to regular agreement proves matching at conorms on all corresponding
positive central translates of the same two tests. The decompositions remain
hypotheses of this implication.
