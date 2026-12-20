# Components at a cameral lift

`CameralComponentsStatement` applies the component calculation of Ngô, §3.9,
pp. 49–53, to the pullback of a smooth affine commutative group representing
the cameral root functor. We work over an algebraically closed field $K$ in
`GoodCharacteristic`. The arc $a$ in the Chevalley base has nonzero
discriminant in $K[[t]]$. The comparison on the disc is `arcRootComparison`
for the given representation of the root functor.

A geometric generic lift $x$ exists. For every such $x$ the lifts form a free
transitive Weyl orbit and the monodromy $\pi$ is computed using $x$.
`CameralComponentResult` uses one branch of the normalization above $x$ for
all of the following data.

* The generic evaluation has a free orbit of size the rank of the cover.
  The branch has the indicated Galois action, centre formula, relabelling
  and Frobenius formulas on cameral classes.
* A homomorphism from the fixed Weil points over $K((t))$ to cocharacter
  coinvariants for $\pi$ has `HasCameralClass` on every point. The generic
  comparison identifies geometric loops with these points.
* The composite on loops satisfies `HasNormalizedComponents`. In particular
  it is surjective, and the component group for the relative identity
  component is identified with those coinvariants via the quotient by
  integral points of the connected Néron model. The map to the local Picard
  group for the full group has finite kernel on geometric points. Its
  component sequence uses the induced boundary from the special fibre.

These assertions combine the normalized model and geometric component
sequence with the explicit tame class. The identification of dual groups
requires a further calculation of the image of the boundary.
