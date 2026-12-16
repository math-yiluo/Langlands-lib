# The quotient pseudofunctor on the big site

Let \(G\) act on \(Z\) over \(S\). For a test scheme \(X\to S\),
`QuotientObject.Fiber G Z X` is the groupoid of fppf scheme torsors
under \(G_X\) with an equivariant map to \(Z_X\).

For \(f:X\to Y\) over \(S\), `restrict` uses the torsor restriction
from `TorsorPseudofunctor`. Compose the pullback of the equivariant map
with the comparison \((Z_Y)_X\simeq Z_X\). The comparison is equivariant
for the corresponding identification of groups. This is checked by
evaluating on points over composite test schemes and using the comparison
of group points under iterated base change.

After projection to \(Z\), the new map is the original map to \(Z\)
precomposed with the torsor projection. This formula proves compatibility
of the restricted torsor arrows and of the identity and composition
comparisons with the maps to the respective targets. The coherence laws
then follow by forgetting the equivariant maps, since an arrow is
determined by its underlying torsor arrow. This gives `pseudofunctor`.
Lifting its morphism universe gives `QuotientObject.quotient G Z` with
groupoid fibres in the same universes as `FppfTorsor.classifying G`.

`FppfTorsor.QuotientStackStatement` asserts that for **affine** \(G/S\)
and every such \(Z\), `QuotientObject.quotient G Z` is a stack for
`Scheme.fppfTopology.over S`. Both descent for arrows and effectiveness
for objects are part of the assertion. This internal statement is
motivated by descent for the underlying torsors together with the sheaf
condition on morphisms into \(Z\). The equivariance condition can be
tested after restriction to a cover. The file proves the pseudofunctor
laws and states the stack property.
