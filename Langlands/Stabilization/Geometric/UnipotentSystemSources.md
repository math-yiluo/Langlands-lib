# Source labels from simultaneous coefficient recursion

The proper terms of J. Arthur, *A stable trace formula I. General
expansions*, §7, (7.1)–(7.4), use coefficients from the same recursion
on the chosen auxiliary groups. This matters in the rearrangement on
pp. 139–140, where the same source can occur in different expansions.

`CoefficientSystem.Resolved` records a solution of the simultaneous
coefficient equations, its support properties, and closure of its range
under the auxiliary inputs. `resolve` obtains these data from
`CoefficientInductionStatement` and the system's `Inputs`. For a fixed
system satisfying these hypotheses, `cases_eq` uses uniqueness to show
that all such solutions give the same set of cases.

`CoefficientCase.setting` forgets the coefficient families. It is
injective within `Resolved.cases`, since the index of the recursion is
precisely a setting with a membership proof. `lowerFamilies` selects
the smaller coefficient families by closure. Each resulting auxiliary
case belongs to the range by `auxiliary_mem`, so `auxiliary_eq` identifies
it with the case at the prescribed `next` index by comparing settings.
This argument concerns fixed input data. It gives no identification of
distinct geometric settings.

At the enlarged set of places, `AtLevel` requires membership of the
ambient group and its proper Levi cases in the range. `sources` then uses
`lowerFamilies` and the traces from `PlaceLevel` to present the stable
source labels. For the distinguished summand the source is the enlarged
case itself. For a proper summand it is an auxiliary case. Thus
`sourceLabel_mem` and `label_mem` place the source of every stable term
back in the same range, including those coming from proper Levis.
