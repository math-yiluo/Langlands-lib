# Common sources and the alternating packet

Fix an elliptic chart $E$ in a rotation model of degree $2(m+1)$, with $m>0$. The square root is `EllipticFrame.orientedRoot E`. Write $C$ for the chamber, $w$ for `C.descending hn`, and $J$ for a chart with alternating signs. A `Chamber.StableSource` at $J$ and a functional $L$ requires two properties.

* The full weight `stableWeight w` coincides with the weights of $C$ in chamber order, including the final zero.
* There is a spin element and a splitting cycle giving `EllipticClifford.CommonFrame` at $J$ for $w,L$ and the selected root. In particular the chart and based data are fixed before the targets and Weyl sections in the expansion vary.

For discrete matching data, `Chamber.stable_iff_source` proves that existence of such $J,L$ is equivalent to outer stability of the orthogonal section. Indeed `MatchesOrthogonal.stable_iff_zero` applied to the ordered spectrum detects a zero weight. Every weight in $w$ is positive. Thus a zero occurs exactly when the full weight equality holds. Starting with any alternating chart supplied by `stable_alternating_chart`, apply `alternating_orbitFrame` to the strictly decreasing positive list $w$ and retain the chart of the resulting common frame.

Every such source satisfies `E.Stable J` by `stable_of_commonFrame`, so the chart can be used directly for `Frame.alternatingPacket_quotientSum` and `Frame.alternatingPacket_iff`.

## The orbit of the source

The orbit here is the coadjoint orbit under real special isometries. By `lift_specialOrbit` a member can be written by precomposition with the action of a spin element whose vector image is real special. The converse follows from equivariance. Reality of the vector image is preserved by products and inverses, using the real symmetry and the paired transpose. Composition and cancellation then give `specialOrbit_eq_of_mem`.

The based data express the chart differential as precomposition of $L$ by a real spin element. Hence both have the same orbit. Applying `specialOrbit_differential_eq` at $J$ proves `StableSource.orbit`, identifying this orbit with `signedOrbit` at the alternating signs and the real weights $w$.

## Detecting a class

Assume connected real points, a compact Cartan with preconnected subgroup, a positive system, independent frame forms, Haar measure on `R.zeroGroup`, discrete matching data, an oriented spectral placement and a rotation model over $E$. For an oriented class $X$, `Frame.SupportsSource` asks for an oriented exponent in its support whose rotation differential in $E$ has $L$ in its real special orbit.

By `inRotationCone_iff_mem_source` this orbit condition for **any** such exponent is equivalent to `InRotationCone` for $X$. In one direction the cone test gives alternating support signs, so `specialOrbit_of_mem` identifies the orbit with that of $L$. In the other direction orbit membership gives equality of the orbits, and `alternating_cone` puts the Whittaker covector in the required asymptotic cone. Each class has an oriented supporting exponent, so the existential test is equivalent as well.

Consequently `existsUnique_supportsSource` selects a unique class independently of any choice of orthogonal blocks. With blocks indexed by a finite ordinal, `alternatingPacket_one_iff_source` identifies this class as exactly the trivial row of the alternating packet. This is an orbit characterization. It does not assert existence of a Whittaker functional on the representation.
