# The selected entry in the normalized Whittaker comparison

The compact-model applications are internal to the rational points of one connected reductive group scheme by `C.level.reductive`. In particular the translated identity requires the conjugator in that group. For the full even orthogonal case the determinant-minus-one lift and conjugator lie outside \(SO\). A separate passage from the connected residual calculation to the disconnected group is needed.

For the nonarchimedean reduction of AGIKMS v3, Theorem 1.8.1 and §§2.1–2.3, `PositiveStep.framed_value_of_entry` and `framed_exceptional_of_entry` apply the comparison to a same-Levi family specified on its regular domain. They require no separate measure or integral realization for the selected pair.

## Completing the meromorphic family

`LeviParabolic.MeromorphicEntry.congr_away` allows the values on the zero set of a nontrivial entire function to be changed. Multiply the old denominator and each numerator coordinate by this function. The product denominator is nonzero somewhere by analytic uniqueness. Only points where both factors are nonzero enter the expansion. `SameLeviFamily.OtherEntries` records the meromorphic conditions on every ordered pair except the selected one.

`IntegralFamily.presentation_of_regular` uses this argument with an entire function detecting the regular domain. It completes meromorphy from the remaining entries. On the initial domain the identified operator is the inverse translate of the Weyl integral. `presentation_of_entry` therefore supplies both the required invariant quotient measure and an accumulating overlap.

## Ordinary and exceptional applications

On a positive step, the simultaneous denominator of `LeviExpansion` detects regularity. The initial domain is open by continuity of the parameter line and is nonempty by positive convergence. The source and pullback parabolics belong to the same-Levi set by the standard family memberships. For the ordinary equation the supplied entry must coincide with `leviEntry` wherever the denominator is nonzero.

For the exceptional equation the identification is with the inverse translate of the **original** Weyl operator obtained from `fromResidual`. The proof uses `fromResidual_entry` for meromorphy. The original representative lies in the compact subgroup because it is the residual representative times the conjugator. Both the initial and regular sets are preserved.

The final two proofs use these presentations in `FramedValue`. The canonical normalized value is still required to exist. The frame and its graded matches, the grade comparison for the maximal coefficients, the positive chain, Jacquet continuations, signed stability, identification on the regular domain and meromorphy of the other entries are explicit hypotheses. The result gives no assertion about a particular parameter until these data have been verified.
