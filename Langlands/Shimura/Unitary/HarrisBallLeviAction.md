# The Levi action and the reflection trivialization

The complex Levi subgroup consists of invertible matrices commuting with the
signature matrix. Such matrices are block diagonal with respect to the positive
and negative coordinate blocks. A form-preserving matrix fixing the origin
belongs to this subgroup. The fractional-coordinate formula gives vanishing of
its upper right block, and preservation of the form gives vanishing of its
lower left block.

The Levi factor \(J(a,z)\) of the fractional action belongs to this subgroup
throughout the closed ball. Its inverse is \(J(a^{-1},a\cdot z)\) by the
multiplication formula. On the open ball the reflection \(s_z\) interchanges
the origin and \(z\). The function `ballLeviTrivialization` is \(z\mapsto
J(s_z,z)\). It is continuous there by continuity of the reflection and of the
Levi factor where the fractional denominator is nonzero.

For \(y=a^{-1}\cdot z\), the compact cocycle is \(\kappa(a,z)=s_z a s_y\).
Its Levi factor at the origin equals the matrix itself. Applying the
multiplication formula to the three matrices and using
\(J(s_y,0)J(s_y,y)=1\) gives
\[
\kappa(a,z) J(s_y,y) = J(s_z,z) J(a,y).
\]

`BallLeviAction` packages a continuous multiplicative action of the complex
Levi subgroup by complex continuous linear maps. Its restriction to the
origin stabilizer is isometric. Applying the action to the preceding identity
gives `BallLeviAction.trivialization_equivariance`. With the supplied bound
on the squared operator norm times the invariant ball density, the action of
\(J(s_z,z)\) defines the weight `BallLeviAction.sectionWeight`.
