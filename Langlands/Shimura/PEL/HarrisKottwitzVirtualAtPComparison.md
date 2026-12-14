# Local correction in a polarized virtual frame

`VirtualWitt.HasLocalComparison` requires that for every injective, spanning, Frobenius-compatible element of the comparison space, some involution-fixed unit of the generated field tensored with the $p$-adics changes the polarization pairing into the prescribed Hodge pairing up to a single scalar.

`hasLocalComparison` assumes norm matching, the multiplier valuation, regularity, the listed polarization and action identities and alternation on the dual isocrystal. It descends the frame pairing to the unramified field. Naturality of the frame operator gives adjoints for both actions on this pairing. For the left action one extends by tensor linearity, and for the right action one uses the recovered action in coordinates transported by the inverse norm conjugator. The right action commutes with the twisted operator because pullback commutes with Frobenius.

`exists_local_unit` now gives the comparison. Alternation on both sides moves the correction to the first argument. Tensor induction identifies the translated right action with precomposition by the local pullback action, giving the asserted identity on the original frame. This is a local unit comparison before choosing a rational representative.
