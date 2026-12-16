# Matching frames with the same period

The reflex degree used in the local test and the period used in a virtual
datum can be equal by a theorem. `periodExtension` replaces the degree in
the cyclicity proof while keeping the field, embedding and Frobenius maps.
`IsVirtualFrame.atPeriod` transports the frame along this equality of degrees.

`matchesAtP_of_frame` combines this transport with
`IsVirtualFrame.of_twistedConjugate`. It identifies the supplied period
endomorphism with the Frobenius of the datum, and uses `changeForm_one` to
express the resulting comparison for the unchanged polarization.
