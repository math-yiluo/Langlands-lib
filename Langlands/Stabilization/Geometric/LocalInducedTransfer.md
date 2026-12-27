# Induced arguments of the individual difference

This module gives a transfer argument for the vanishing on properly
induced arguments used in Arthur, *A stable trace formula III*, §3,
Proposition 3.1 (pp. 34, 38–39). It works on the duals of the orbital
quotients. Induction is the transpose of the corresponding constant
term, `TargetLevi.restrict` on auxiliary tests and `SourceLevi.constant`
on ordinary tests. The geometric inputs can be singular.

## Transport of geometric support

`transpose_supported_image` treats a continuous map $j$ of parameter
spaces and a test map $L$ commuting with the projections for clopen
sets and their inverse images. For finite $S$, a distribution supported
on $S$ kills the tests away from $S$. A test away from $j(S)$ has zero
projection on some clopen neighbourhood of $j(S)$. Its image under $L$
has zero projection on the inverse image, so the transpose of $L$ sends
the distribution to one supported on $j(S)$.

For `TransferParameters.geometric`, use `geom_has_finite_support` for the
stable parameters downstairs and `TransferParameters.project` for the
norm map. Jordan decomposition and the assumed orbit representatives
on source fibres over norm values give finite rational orbit support
on the source.

`RestrictionParameters` specifies a continuous map on stable parameters
for a Levi inclusion, compatible with the ambient regular indices on the
common regular locus. `RestrictionParameters.project` checks the clopen
projection identity on that locus using `TargetLevi.eval` and stable
separation. `RestrictionParameters.geometric` applies the same support
argument to show that induction preserves stable geometric distributions.

## Vanishing by descent

`InducedDiagram.induced_individual` assumes both parameter compatibilities,
source orbit representatives at the norm values, and the equality of the
regular values of the two compositions of transfer and constant term.
Stable separation upgrades this equality to the test quotient. Transposing
identifies the transfer of the induced distribution with induction of its
transfer. By the geometric support results, `individualDifference_eq`
applies to the former input and `InducedDiagram.induced_defect` to the
latter. The individual difference is the negative of that defect, hence
zero. This uses the ordinary and endoscopic descent formulas at the
transferred argument, the prior comparison hypothesis and the selection
of the terms with nonzero descent coefficient. It makes no comparison
assumption at the given proper Levi.
