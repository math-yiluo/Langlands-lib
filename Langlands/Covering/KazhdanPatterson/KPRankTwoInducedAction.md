# Outside action on induced convolutions

`HasOutsideType` records the normalized left Borel law at each outside finite place and the values of both inducing characters at the uniformizer. `LeftFixedOutside` requires invariance of the test under the local spherical subgroups on the left. These two hypotheses concern separate functions.

`HasOutsideType.convolve` transfers the left Borel law from the function to its right convolution. The left invariance of the test gives right invariance of the convolution by Haar substitution, so `ordinarySection_of_multiplier` applies even when the original inducing characters are ramified. This proves the outside section condition for `sectionWord_eq`.

`RealizesSectionWord.induced` applies this calculation to a parameter twist. The identity `parameterTwist_inducedConvolution` identifies both twisted induced convolutions with right convolutions of that twisted function. The nonvanishing height factor cancels.

Finally, `exists_lineWordTests` uses the finite word construction and `LineWordAction.of_induced` to obtain the same scalar identity for the convolved Eisenstein series. The hypotheses include the standard expansion property for left finite tests and `HasOutsideType` on the imaginary twists of the inducing vectors. Every resulting test realizes the word on all continuous scalar functions, so `RealizesSectionWord.operator` also applies on the canonical quotient. These are internal consequences of the indicated expansion and transformation laws.
