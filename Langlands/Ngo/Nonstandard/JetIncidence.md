# The prescribed jet locus from local incidence bounds

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§4.7.1, 8.6.6 and 8.8.7, motivates the following criterion for the geometric section needed in the nonstandard comparison. The two possible obstructions reflect the avoidance of a high codimension locus and transversality away from the prescribed discs.

## Geometric criterion

For compatible cameral coordinates and a prescribed tuple write $c=n\cdot |\iota\times\mathrm{Fin}(N)|$ for the number of coefficients. `CameralJetCoordinates.HasIncidence` requires that the ambient affine scheme represent the section functor and that there be a subset $S$ of codimension strictly larger than $c$. Every vector with the prescribed restriction over any algebraically closed extension whose point is outside the allowed open must either land in $S$ or satisfy `MovingJet.HasFailure` for this representation. The latter requires simultaneous charts on distinct discs with a moving jet of coheight at least two and $n$ rational jet blocks over fields of definition of the moving point.

`generic_mem_of_incidence` takes the geometric representative of the generic point of the prescribed fibre from `LinearJetFiber.generic_vector`. Its coheight is exactly $c$ by `coheight_fiber`, so it cannot belong to $S$. If the moving test holds, `MovingJet.HasFailure.cost` gives coheight at least $c+1$ assuming flat joint evaluation. This contradiction places the generic point in the allowed open.

`CameralChartData.incidenceThreshold` takes the maximum of the interpolation threshold for the fixed jets and the flat evaluation threshold for one additional point. It gives surjectivity and, under `HasIncidence`, a geometric section in the open with the prescribed jets by `hasSection_of_generic`.

## Application to paired fibres

`HasIncidenceModels.jetModels` applies this criterion to an arbitrarily positive square twist, raising the requested degree cutoff before selecting the twist. `LocalPair.HasIncidenceProducts.jetProducts` keeps the local integral and Picard data unchanged. The theorem `nonstandard_of_incidence_products` then uses `nonstandard_of_jet_products` with the ten named support statements.

The theorem still assumes the compatible coordinates, the geometric tests outside the open, the comparison map, the paired trace realizations over allowed parameters and the local Picard hypotheses. The estimate on $S$ and the local jet tests have to be established for the particular excluded loci in a geometric application. The representations of the section functor and the coordinate bijections enter through their stated tests, with no general compatibility theorem between them required here.
