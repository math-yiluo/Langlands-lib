# The enveloping center on compact-finite vectors

`coverCompactFiniteCenterAction` restricts the enveloping action in the Lie
algebra coordinates of the base to the center. For an irreducible unitary
Hilbert representation with the given admissibility hypothesis on the lifted
maximal compact, `coverCompactFinite_center_scalar` proves that every element
of this center acts by a scalar. The theorem assumes inner type, a minimal
parabolic pair and Haar measures on the cover and its maximal compact, with
the latter normalized.

This is a consequence of two compact-finite results. In the nonzero case,
`coverCompactFinite_exists_stableGenerators` gives a nonzero finite-dimensional
generating space stable under the center. Restriction to it gives an eigenvector
of the chosen central element over the complex numbers. In the full module,
the corresponding eigenspace is stable under the real Lie action by centrality,
and under the lifted maximal compact by `adjointEnveloping_cover_center` and
covariance of the enveloping action. `coverCompactFinite_eq_bot_or_eq_top`
therefore makes this eigenspace the whole module.
