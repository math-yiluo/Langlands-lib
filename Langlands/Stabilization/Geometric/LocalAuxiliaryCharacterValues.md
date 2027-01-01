# Supplementary values with full central character

Arthur, *A stable trace formula III. Proof of the main theorems*, §3,
pp. 28–29 and 36–39, evaluates the supplementary map at stable arguments
of the auxiliary extension in (3.2′) and gives the compact correction
in (3.9). Here `RealizesAt` supplies the identity for stable geometric
arguments with the kernel character and the vanishing condition on
the localization of the global datum. The target subspace is required
to lie in the space of full-character orbital classes. This holds by
the first factor in the intersection defining `individualTarget`.

`ker_le` shows that the stable sum over heights annihilates the kernel
of projection to the full character. In fact, it is the pairing with
the value of the supplementary map, so `FullCentre.pairing_zero` applies.
`descend` factors the weighted sum through the corresponding quotient
and `descend_project` computes it on the image of a stable distribution.
Thus `character_value` gives the evaluation identity on the projected
geometric space, and `character_basis` shows that the identity on any
full basis determines the orbital class.

For any lift of an argument, `character_lift` computes the result as a
sum using the stable part and source input at each height. For a lift
supported at a single parameter, `character_fibre` reduces the sum to
one term. `descend_zero` proves the descended functional vanishes if
the global datum localized at the specified finite place is nonelliptic.

Given the compact map and the correction identity in the ambient
orbital space, `correction_mem` derives the full character of the
correction by subtraction. `character_correction` expresses the value
as the projected distribution on the compact class minus its extension
on the correction, by additivity and `extendCharacter_compact`.

Here `h : H.HeightComparison D` relates the full chart $D$ to the
projected chart on which `RealizesAt` is evaluated. A compact cut in the
projection may involve several full heights modulo the kernel. The
pairing used for descent is taken on the whole cut.
