# Lifting pinned isomorphisms of field fibres

Let \(M,N\) be affine pinned models, possibly over different rings, with
specified points of their bases in the same field \(K\). A pinned
isomorphism \(e\) from the field fibre of \(M\) to that of \(N\) induces
an equivalence `pinnedCoordinates` from the integral coordinate root
datum of \(N\) to that of \(M\). Its direction comes from pulling back
characters along the torus isomorphism of \(e\).

This construction relates the field pinning of `PinnedRealization` to
the affine pinned isomorphism theorem. The formula for exponent
characters from `AffinePinnedFieldAlignment` identifies the induced
permutation of roots with the inverse of the permutation in \(e\).
Consequently the equivalence preserves the bases. Evaluating the
character formula on arbitrary test schemes gives the torus equation
of `IsAffineSolution`. For a simple root of \(N\), its corresponding
simple root of \(M\) maps back to it under \(e\). The equation on root
vectors now follows from the pinning condition on \(e\) and the
description of the field vectors in `fieldPinning_rootVector`.

Suppose that \(T\) maps to both bases and has a \(K\)-point inducing the
specified points. `exists_lift_fieldPinning_iso` gives an isomorphism
of the groups pulled back to \(T\) whose pullback to that point is the
underlying group isomorphism of \(e\). Indeed, the affine pinned
isomorphism theorem supplies a comparison on \(T\) with the prescribed
coordinate data. Its restriction to the field and the original
isomorphism both solve the same comparison equations, so uniqueness
over the field identifies them.

Taking \(N=M\) and both maps to be the identity gives
`exists_lift_fieldPinning_aut`. Every pinned automorphism of the
field fibre lifts to an automorphism of the group over the base ring.
The proof removes base change by the identity using its canonical
isomorphism and checks compatibility with pullback to the field.
