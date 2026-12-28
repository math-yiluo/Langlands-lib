# Proof of the change of frame normalization

`Langlands.Endoscopy.Tempered.normalizeFrame` takes the compatible
stabilizer Haar measure $dh$ from the frame hypothesis. Apply
`IsCompatible.smul_smul` with ambient multiplier one and stabilizer
multiplier $a^{-1}$. This gives a compatible quotient measure $a\nu$ for
$a^{-1}dh$. The scaled stabilizer measure is still Haar and right
invariant. On the same compact open sets as before, its real volume is
$a^{-1}$ times the old volume, giving frame coefficient one.

Use $a\nu$ to build the new orbit term, retaining the measurable structure
and using integrability under scaling by a finite nonnegative real. By
linearity of integration in this scaling, the new orbital distribution is
$a$ times the old one. The new weight is the old weight divided by $a$,
so the scalar cancels in the weighted distribution.
