# Closed spans of compact-profile packets

`cuspidalDatumShapePacketClasses` collects the canonical \(L^2\) classes of
compact-profile packets for a fixed block shape. The inducing data range over
cuspidal realizations with trivial positive split-centre action on each block.
`cuspidalDatumShapePacketSpan` is their closed linear span.

`GeneralLinearCuspidalDatumPacketTranslationStatement` asserts that each
right translate of a generating packet class belongs to this closed span.
Continuity and linearity then give invariance of the whole span.

`generalLinearCuspidalDatumUnfoldedDetection_of_packetTranslation` derives
unfolded detection from this translation property. Unfolding identifies each
test integral with the corresponding class pairing up to a nonzero scalar.
Uniqueness of the class of a continuous form identifies the class supplied
by unfolding with the generating class. Thus the original vector is
orthogonal to the span. Since right translation preserves inner products
and the span is invariant, every right translate of the vector is
orthogonal to the span. Each individual datum packet space is contained in
that span, so `generalLinearCuspidalDatumDetectionFromTranslates` applies.
