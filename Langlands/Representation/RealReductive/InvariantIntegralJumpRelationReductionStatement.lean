import Langlands.Representation.RealReductive.InvariantIntegralJumpRelationStatement
import Langlands.Representation.RealReductive.InvariantIntegralJumpIdentityStatement

/-!
# Reduction of Harish-Chandra's jump relation to the jump identity

`InvariantIntegralJumpRelationReductionStatement` is the implication

```
InvariantIntegralRegularityStatement →
  InvariantIntegralJumpIdentityStatement → InvariantIntegralJumpRelationStatement
```

at the universe levels `u` of the algebra `𝔸` and `v` of the group `G`. The jump relation
asserts the existence of a normalized root plane, the Cayley transform `𝔥'` with its
properties, the regularity of the points over a semiregular point of the wall, the existence
of the one-sided limits and the jump identity; the jump identity is its analytic part, and the
regularity statement bounds the derivatives of the invariant integral, which gives the
one-sided limits. The module states the implication and does not prove it.
-/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

/-- **Reduction of the jump relation to the jump identity** (Bouaziz 1994, §3.2, the jump data
and condition I3, printed pp. 579–580): `InvariantIntegralRegularityStatement` and
`InvariantIntegralJumpIdentityStatement` imply Harish-Chandra's jump relation
`InvariantIntegralJumpRelationStatement` at a noncompact imaginary root. -/
def InvariantIntegralJumpRelationReductionStatement : Prop :=
  InvariantIntegralRegularityStatement.{u, v} →
    InvariantIntegralJumpIdentityStatement.{u, v} →
      InvariantIntegralJumpRelationStatement.{u, v}

end Langlands.RealReductive
