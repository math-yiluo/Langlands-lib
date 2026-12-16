# Changing the level of a corrected frame

Let $s$ be the first or middle axis and $b$ the unit used in the
complementary twist. Write $t=b^{-1}$ in the first case and $t=1$ in the
middle case. `FrameAxis.twistLevel` is the additive automorphism
$z\mapsto\sigma(t)zt$. Replacing $b$ by $b^{-1}$ inverts this map, and
it commutes with the involution.

`IsComplementFrameTwist.deviation_twistCube` describes the change of
the norm deviation when the coefficient changes from $a$ to $d$.
The distinguished displacement coordinate transforms by `twistLevel`.
In the remaining quadratic term the scalar $1-e$ projects to the
complement. There the substitution of $\sigma(b^{-1})i$ for $i$ cancels
the change of inverse coefficient by `IsComplementFrameTwist.coeff_inv`.
The common right factor on the three entries then contributes exactly
`twistLevel` by sesquilinearity.

For congruence levels at both coefficients, stability under right
multiplication and adjunction makes the level lattice invariant in both
directions. If it is compact open in a second countable Hausdorff
topological ring with Borel measurable space, `measurePreserving_cube`
shows that `twistCube` preserves additive Haar measure restricted to the
cube. Indeed `IsComplementFrameTwist.bijOn_cube` gives a bijection
of that nonempty compact open set. The map is an additive homeomorphism,
so uniqueness of additive Haar measure normalized on the cube gives
the equality before restriction as well.
