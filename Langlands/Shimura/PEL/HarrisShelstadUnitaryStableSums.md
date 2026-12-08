# Stable orbital integrals on the Harris multiplier slices

Let \(G_1\) be the norm-one slice of the real Harris similitude group and \(U\) its multiplier-one subgroup. The chart `harrisNormOneGroupChart` identifies \(U\) with \(\prod_\tau U(p_\tau,n-p_\tau)\), where \(p_\tau=n-1\) at the distinguished place and \(p_\tau=n\) elsewhere. At a positive multiplier \(m\), multiplication by the central scalar \(\sqrt m\) takes the normalized point back to the original multiplier level. The function on the unitary product is `orbitalTest` pulled back along the inverse chart, with this scalar included in `orbitalTest`.

## Results

- `weightedOrbitalIntegral_unitary_eq` compares finite stable class sums at a semisimple Harris point of positive multiplier and at its image after normalization. The two packages have the same trace-density scale, and the unitary ambient Haar measure comes from restricting the Harris slice measure to \(U\) and transporting it along the chart. If each unitary representative is given the weight \(\varepsilon\) times the centralizer sign of its Harris class, the sum equals \(\varepsilon\) times the Harris stable orbital integral, provided the Harris orbit functions are integrable.
- `stableOrbitalIntegral_unitary_eq` gives equality of the ordinary stable orbital integrals at a regular semisimple point of positive multiplier. All the Harris centralizer signs in the sum are then one.
- `nonempty_orbitalMeasures` constructs compatible Harris orbit measures of any positive trace-density scale at a semisimple point. `nonEllipticStableClassMeasures` collects these measures into a stable class package at a non-elliptic semisimple point.
- `hasNonEllipticStableVanishing_unitary` transfers regular non-elliptic stable vanishing for a Harris test function to `orbitalTest D γ₀ f.toFun` pulled back along the inverse unitary chart, at every positive trace-density scale.

## Proof

The multiplier is constant on a Harris stable class. Dividing by the same nonzero central scalar preserves the placewise matrix conjugacies and the commutants of the matrices. The proof pulls each unitary orbit package back to \(U\) through the chart, transporting the trace density on the centralizer and Weil compatibility on the quotient.

The finite unitary class sum is partitioned according to the Harris class containing the normalized representatives. In each part, distinct unitary representatives meet every \(U\)-conjugacy class inside the corresponding \(G_1\)-class. The open subgroup comparison in `HarrisShelstadUnitaryOrbits` replaces the sum of their orbital integrals by the single Harris orbital integral. The weight is constant on each part.

Existence of the Harris orbit measures follows by scaling the normalized centralizer Haar measure and applying `compatibleMeasureExists`. For vanishing, the inverse chart of a regular non-elliptic unitary point has the same properties on the Harris side and lies at multiplier one. The regular comparison gives vanishing there. The scalar \(\sqrt{|\nu(\gamma_0)|}\) in `orbitalTest` takes the multiplier-one subgroup to the positive multiplier level \(|\nu(\gamma_0)|\). This is the level of \(\gamma_0\) when its multiplier is positive. The central character expresses this pullback as a constant multiple of the restriction at multiplier one, and that constant factors out of the sum.
