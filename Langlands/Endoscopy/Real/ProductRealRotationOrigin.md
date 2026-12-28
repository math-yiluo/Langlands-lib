# A separate reference chart for the occurrence pairing

Fix an even orthogonal chamber of degree $2(m+1)$, a Cartan frame and occurrence coordinates. The signs $z$ of the chart for the rotation model enter the computation of `supportSigns` by sorting the absolute weights in the support. Choose $z'$ with as many positive planes as $z$. The character `Frame.supportPairingAt` uses the same sorted signs $r$ but evaluates the label of $r/z'$ in an ordered presentation. This allows the reference to be chosen independently of the chart that realizes rotations in the given frame.

`supportPairingAt_one` characterizes the trivial character by $r=z'$. To see this, the relative label of $z'$ itself is trivial on every component by surjectivity of the plane projection. Then use injectivity of `componentLabel`. In the setting of `supportSigns_bijective`, `supportPairingAt_unique` gives exactly one such oriented class.

For a discrete matching parameter, an oriented placement and a presentation $S$ in absolute weight order, let $y$ be a dual centralizer element. At its projected component, `supportPairingAt_apply` gives

$$\langle y,X\rangle_{z'}=L_{z/z'}(S.E^{-1}y)\,\langle y,X\rangle_z.$$

Here $L$ denotes `signLabel` and the rightmost character is `supportPairing`. The proof compares both ordered presentations with $S$ and applies `rotationLabel_changeBase`.

## Characterization on strong rotations

Assume connected real points, a compact Cartan with preconnected subgroup, a positive system, independent frame forms, Haar measure on the norm-one group, matching discrete data and oriented exponent, a rotation model with complex chart $E$ of signs $z$, a real packet projection and both restricted trace models as in `Frame.supportPairing_jointSum`. Choose a second complexified real chart $J$ of signs $z'$ with `E.Stable J`. The rotation lifts still use the model chart. The conjugator invariant used in `jointSum` now starts at $J$.

`supportPairingAt_jointSum` identifies the character weighted by this column at any such lift with the ambient numerator sign times that joint sum. Given the invariant for $J$, a common marking produces an invariant for $E$. Apply the comparison at $E$. The change of reference multiplies each side by the same scalar by `jointSum_rebase` and the displayed formula.

`supportPairingAt_iff` says that among arbitrary complex coefficients on the oriented classes these identities at all strong rotations determine the column. Indeed, at each strong Cartan point the model rotation has the identity conjugator. `IsRotationInvariant.rebase` gives the required invariant for $J$ there, so `weightedCharacter_strong_iff` separates the coefficients. The argument requires the two restricted trace models and does not identify the unique trivial row with a generic representation.
