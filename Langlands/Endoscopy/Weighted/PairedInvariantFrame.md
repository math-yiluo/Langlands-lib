# Compatible invariant metrics on the real cocharacter spaces

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §3.7,
p. 140, chooses corresponding positive definite forms via the nonstandard
map. Halleck-Dubé, Remark 17.7, p. 173, uses compatible real measures.
`PairedInvariantFrameStatement` gives a simultaneous choice on the ambient
real cocharacter spaces. It concerns the real metric used for the weights.
The torus Haar measures are a separate choice.

Write $j_*$ for `realPush ψ`, the transpose of rational pullback on
characters, and $n$ for the rational rank of the first character lattice.
For every `CommonAction` of a finite group there is a frame
$e : \mathbb R^n \simeq X_*(T_1)_{\mathbb R}$ for which $e$ and
$j_* e$ both satisfy `InvariantFrame`. That is, on each side the norm in
these coordinates is invariant under the full Weyl group and the given
finite group. Moreover for any finite-dimensional real inner product space
and any frame $e$ on the first side, these two invariance conditions are
equivalent between $e$ and $j_* e$.

This supplies the invariant metric in `PairedLocalIdentity`. The equality
of the associated fixed and relative Levi subspaces and of the projected
volumes in these coordinates is the content of `PairedWeightSpacesStatement`.
