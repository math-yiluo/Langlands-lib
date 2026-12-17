# Projecting to the twisted compact Levi type

For a `BottomTest` with embedding $f$ of the Levi type $\mu$ in $\tau$,
`BottomTest.projection` is the linear retraction obtained from the direct
sum of the image of $f$ and the strictly lower grading spectrum. It projects
to the image along that complement and uses injectivity of $f$ to return
to $\mu$. The lemmas `projection_f` and `projection_lower` give its values
on the two summands.

Under `HasRootGeometry`, `fixes_grading` shows that the compact Levi fixes
the grading point. Its compact lift is imaginary times a central real Lie
algebra element by `imaginary_of_inclusion` and `lift_central`. The Levi
is of inner type, so its adjoint action fixes this element. Compatibility
of adjoint actions gives the result in the ambient algebra.

It follows that the strictly lower spectrum is stable by `lowerSpectrum_inv`.
On the other summand the intertwining law for $f$ applies directly.
Thus `projection_equivariant` intertwines the restriction of $\tau$ with
$\mu$ twisted by `transferDeterminant`. This construction extracts the
Levi factor from the extremal eigenspace using just the spectral data of
`VoganBottomTest`.
