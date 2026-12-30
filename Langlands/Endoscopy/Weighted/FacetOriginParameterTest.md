# Testing derivatives of tame functions

For a map $q$ from the generic points of an integral model to a Galois
set, `SmallOnTame` tests an integral tangent, translated on the right by
a section $s$, on all model coordinates having tame realizations along
$q$. It asks that their first-order coefficients belong to the maximal
ideal. This internal condition is useful for detecting tangent vectors
by functions given initially only on the generic fibre.

`test_jet` assumes the smoothness and scalar divisibility hypotheses of
`tame_realization_of_integral_translates`. For a tame function $g$, it
requires integrality of the translates on sections and a generic
regular representative of each function
$ p\mapsto\sigma^{-1}g(\sigma q(p)) $. At the identity automorphism we
choose the representative with the specified derivative. The extension
lemma gives an integral coordinate with a tame realization whose generic
image equals this representative. Evaluating the equality at the tangent
and applying `SmallOnTame` shows that the specified derivative reduces
to zero. `jet_smul` also records the effect of scaling a representative
by a field element.
