# Changing the reference chart for an elliptic rotation

Let $E$ and $J$ be complexifications of signed real charts of the same even orthogonal space. Write $z$ and $z'$ for their signs. Their positive plane counts agree by the signature criterion. The equivalence `RotationSigns.changeBase` keeps each assignment and changes the signature used in the relative label. With $L$ denoting `signLabel`, the new label at a weight sign $u$ is the old label multiplied by $L_{z/z'}(u)$, by multiplicativity in the first argument.

For the geometric statements assume `E.Stable J`, so the transition has determinant one. A target chart has this same orientation relative to $E$ exactly when it does relative to $J$, by multiplicativity of transition determinants. This proves `RotationMark.rebase_iff`.

Fix circle coordinates satisfying `StrongRotation`, a target and a conjugator invariant $b$ with reference $E$. `IsRotationInvariant.rebase` gives a conjugator invariant with reference $J$ at the same target, represented by

$$b\,\mathrm{ellipticSigns}(z/z').$$

Indeed a mark with signs $r$ exists by geometric conjugacy. The representatives for $E$ are $\mathrm{ellipticSigns}(r/z)$ times a torus coboundary, by `RotationMark.invariant_iff`. The same coboundary works for $J$ with $z'$ in place of $z$.

For **any** invariant with reference $J$, `pairing_rebase` evaluates the change in the ordinary pairing at the assigned signs $v$ as multiplication by $L_{z/z'}(v)$. In `assignmentFactor_rebase` the full coefficient changes by $L_{z/z'}(u)$ at the weight signs. To see the cancellation, write both coefficients as `blockScalar` using the same mark. The ratio $L_r(v)/L_z(u)$ becomes $L_r(v)/L_{z'}(u)$, and the shuffle and mixed product remain unchanged. Thus `jointSum_rebase` extracts this common scalar from the sum against the same two block traces. This result keeps the circle coordinates, target, weights, placement and trace models fixed.
