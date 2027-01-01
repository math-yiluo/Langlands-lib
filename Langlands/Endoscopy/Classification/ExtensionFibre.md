# The full labels above a connected local factor

This module calculates the finite sum needed when passing from a connected character in a discrete copy to full labels in `ProductSeries`. It concerns an open identity subgroup $H$ of index two with a reflection and a regular Haar measure on the full group. The measure on $H$ is the restriction of the given measure. No packet membership or multiplicity formula is required.

For irreducible admissible labels $\pi$ on the full group and $a$ on $H$, `LocalGroup.Above` means there is a nonzero intertwiner from $a$ into the restriction of $\pi$. `LocalGroup.sum_above` applies to a nonempty finite set of distinct labels above $a$ in which each restriction is identified with another restriction in the set by an equivalence anticommuting with the reflection. The other label can be the same one. For an identity-supported test the sum of the full characters is twice the character of $a$ on the outer average of the restricted test.

To prove this, the reflection acts by an involution on $H$, so it preserves the restricted Haar measure. The calculation at the identity coset in `cosetRestriction` identifies each full character with the restriction character. Irreducible isomorphism classes already ensure distinctness in the finite set. The second part of `cliffordRestriction` now gives the trace formula.

`PacketTable.ExtensionFibre` keeps the determinant permutation $d$ and the restriction equivalences that change the sign of every element of the other component. `exists_of_index` builds this data by forming the sign character of $H$ and using `residualSpectrum`. For a starting label $\pi$ over $a$, `labels` forms the set $\{\pi,d\pi\}$, with a fixed point counted once. The equivalences transport the intertwiner witnessing containment. The set is closed under $d$, so `identity` applies the preceding calculation.

For an arbitrary test $f$, write $f_0$ for its projection to $H$, viewed on the full group, and $c$ for the action of the reflection. `outer_zero` pairs the terms on the outer component by the determinant permutation. Each term changes sign, so their sum vanishes. Adding the identity component calculation gives `trace`,

$$
\sum_{\tau\in\{\pi,d\pi\}}\Theta_\tau(f)
=2\Theta_a\bigl(\operatorname{outerAverage}_c(f_0|_H)\bigr).
$$

Finally, the same calculation with any other starting label above $a$ gives the same sum on every test. Applying a left inverse from full character independence to the two sums recovers their coefficients. Reading the coefficient of the other label proves that it is in the original set. Together with containment this gives `mem_iff`.
