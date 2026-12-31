# Comparing real and finite orbital products

Use a finite family of distinct real places and a finite set `S` of finite
places of a number field, with nonsquare local radicands. A regular global
point in the finite-coordinate window `W` supplies all the local arguments.
At the finite places fix `N`, compatible `Quotients N` and `Sheets d W` as in
`MixedProductOrbits`. This allows ordinary, root or auxiliary readings at
each finite place. A `LiftedTarget` consists of tests in the chosen real
presentations together with ordinary finite torus tests, which are read on
those sheets. `down` transports the real tests back to the torus and keeps
the finite tests fixed.

`LiftedAgreement` compares finite linear combinations of `sourceRow` and
`targetRow`. They multiply the finite orbital product and finite target
reading, respectively, by a real orbital row and a real lifted reading.
`GenuineAgreement` uses the real root orbital sums and genuine tests.
`AuxiliaryAgreement` uses the real auxiliary sums and auxiliary tests.
Both take their real lifts from the same tuple `b` in the pullbacks of the
root and Hilbert projections, indexed by the real samples.

For auxiliary characters `ρ` with smooth complex values (`hρ`), `compareTarget`
applies `realTestComparison` at each real place, leaving the finite components
alone. `down_compareTarget` checks that it preserves descent. Assume at each
real place that `χ` restricts to the norm sign on scalars and that the torus
character `θ` pulled back by the Hilbert map cancels `rootParameter χ`.
`auxiliary_iff_genuine` compares the two equalities directly. The formulas
`auxiliary_eq` and `read_compare` multiply both rows by the product of the
comparison characters at `b`. This unit cancels in the finite sums. The
comparison alone uses the common pullback and does not require that it lie
over the sample.

For descent to regular agreement, `liftedAgreement_iff` requires projection
to the sample and the real orbital formula with its presentation weight.
It uses `read_transport` and cancels that weight, then invokes
`Mixed.orbitalAgreement_iff` to remove the finite weights. For
`genuineAgreement_iff`, assume the real root lifts project to their samples,
the real class representatives use non-norms `u`, and the regular orbit
quotient measures `ν` are compatible with the Borel Haar group measures
and chosen torus measures. The real formula is `root_eq` for the given
scales and real lambda factors. Finally `auxiliaryAgreement_iff` writes any
auxiliary test sum as a pushforward through `compareTarget` and applies the
direct comparison and genuine descent. The resulting ordinary equality uses
the original source sum and the target sum pushed forward by `down`.
