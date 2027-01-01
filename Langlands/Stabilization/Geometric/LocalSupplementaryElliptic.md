# The locally elliptic supplementary map

This module derives the construction in the locally elliptic case of
Arthur, *A stable trace formula III*, §3, (3.2′) and (3.9), pp. 28–29
and 37–39, for a family of compact inputs depending on height.
`regularAt` evaluates the supplementary stable row on the test at the
height of its regular argument.

`cuspidal_of_individual_rows` allows even the compact input to depend on
the regular argument. For each of the specified proper Levi restrictions,
the induced regular evaluation is the evaluation at the ambient image.
`IndividualDescent.vanish` gives zero as a linear form on compact inputs
by descent and the lower induction hypotheses. Hence every regular
evaluation of the restriction vanishes. The regular criterion for
cuspidality gives zero constant terms at every height.

`SupplementaryDatum.ellipticAt` uses a globally elliptic nonprincipal
datum with its specified localization at a finite place. For an index in
the elliptic comparison data, `LocalizedLevi.elliptic` gives ellipticity
of the localization. The matched equations for compact distributions
identify the supplementary distribution with the individual difference
on stable geometric arguments. This identity applies both to regular
evaluations and to each height component of a singular argument.

Assume the compact germ property on a separating locus, the regular
character and modification identities, admissibility, the section bound
and the hypotheses on the full central character and heights required by
`FullCentre.exists_sliced`. Apply that construction to the individual
difference, then the cuspidality criterion above. Summing the slice
identities gives the pairing with `byStableHeight` on all stable geometric
arguments. Separation gives uniqueness. The linear compact variant has
the modified regular values and pairs with each singular argument as the
sum of this same stable value and the value of the correction.

In `ellipticAt` the full and projected auxiliary charts satisfy
`H.HeightComparison D`. Finitely many full heights up to kernel
translation suffice on each slice of the auxiliary target.
