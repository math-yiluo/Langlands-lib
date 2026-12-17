# Comparing an arbitrary normalization with a geometric fibre

Suppose \(Y\to A\) has a group action over \(A\) and \(M\) is an equivariant
simultaneous normalization over \(b:S\to A\). The family over \(S\) has the
pullback action `changedAction` and the normalizing space carries `lifted`.
The two projections of the pullback give `lifted_comm`.
For \(t:\operatorname{Spec} K\to S\), the direct fibre over \(bt\) maps to
the family over \(S\) by `fibreMap`. The map uses the canonical isomorphism
between iterated and direct pullbacks. `fibreMap_comm` proves compatibility
with `fibreAction` by checking the projections.

Assume \(K\) algebraically closed and the reduced curve hypotheses over
\(S\) and at the direct fibre. By `simultaneousNormalizationFibers` the
base change of the normalization is an ordinary normalization of the
iterated fibre. Both fibres are Noetherian by projectivity over the field
and their isomorphism. The direct fibre is reduced because its projection
from the fibre over the unique point of \(\operatorname{Spec} K\) is an
isomorphism. Finiteness, normality of the source and birationality thus
identify the composite with the canonical isomorphism as a normalization
of the direct fibre. Uniqueness of normalization gives `compare_normalization`
for any other normalization of that fibre.

`unique_over_fibre` takes a map from a normal scheme to the direct fibre
that sends generic points to generic points. Any lift to the total
normalizing space over the prescribed map to the family factors through
the base change by the pullback property. There the normalization lifting
property makes the lift unique. In `compare_lift` the map into the direct
fibre is the given normalization followed by a group automorphism.
Birationality and the homeomorphism on points give the generic point
condition. Uniqueness identifies the two ways to act and project to the
total normalizing space.
