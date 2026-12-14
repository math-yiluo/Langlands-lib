# Charts compatible with the trace formula levels

`IsTraceChart c` requires the rational prime to be good for the division datum and the component orders of `c` to agree with those of `divisionGoodChart`. The chosen good chart satisfies the condition. Every such chart is integral in `divisionIntegralBasis` and gives the prescribed levels `divisionGoodLevels` and `unitaryGoodLevels`.

`exists_finset_of_eventually_traceChart` applies to any predicate on charts that holds for all trace charts at almost all rational finite places. For each fixed compact open adelic similitude level, it holds outside a finite set of rational primes for every chart realizing a component of that level.

## Origin and proof

The reduction combines `exists_integralChart_localImage_of_cofinite` in `KottwitzIntegralChartLocalImage` with `eventually_sameChartOrders` in `HarrisClozelChartTransition`. At almost every prime the image of the compact open level is the level of a chart integral in the fixed basis. Any two charts integral in that basis have the same order by the coordinate criterion, hence the same level since membership tests a unit and its inverse. Thus the image equals the chosen good chart level. By `chartLevel_eq_map_finiteLocalMap` every compatible chart has this same level. Pulling back to the unitary group allows the chart transition theorem to identify the component orders. The exceptional set combines the primes excluded by the local image theorem, the transition theorem and the given predicate.
