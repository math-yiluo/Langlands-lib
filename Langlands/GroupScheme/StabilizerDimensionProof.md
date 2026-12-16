# Stabilizer dimension over a one-point scheme

`Langlands.GroupScheme.ActionStabilizer.fibreDimension` proves
`FibreDimensionStatement` for an action `b` of a group scheme \(G\) locally
of finite type over \(S\). Write \(f\) for the universal stabilizer projection
`(stabProj b).left`. For \(x : T \to Z\), its pullback
\(q : P \to T\) has source the underlying scheme of `fibreGroup b x` by the
definition of base change.

Let \(t\) be the unique point of \(T\). The inclusion `q.fiberι t` of the
residue-field fibre \(P_t\) into \(P\) is a topological embedding. By
`Scheme.Hom.range_fiberι` its image is \(q^{-1}(\{t\})\), which is all of
\(P\) since every point of \(T\) equals \(t\). The inclusion is therefore a
homeomorphism on underlying spaces. This gives \(\dim P = \dim P_t\) for
topological Krull dimension, even when \(T\) is nonreduced.

The instance in `SchemeActionStabilizer` passes local finiteness of type
from \(G \to S\) to \(f\). Thus
`OrbitStratumActionRestriction.topologicalKrullDim_fiber_of_isPullback`
applies to the defining pullback square of \(q\). It gives
\(\dim P_t = \dim f^{-1}(x(t))\), where the right-hand fibre is taken over
\(\kappa(x(t))\). This step accounts for the extension of residue fields
\(\kappa(x(t)) \to \kappa(t)\). Combining the two equalities gives the claim.
