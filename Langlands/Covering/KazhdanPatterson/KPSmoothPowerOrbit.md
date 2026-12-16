# Smooth testing of the central remainder

`KPLeviClass.centralPowerIndex B n S` is the subtype of rational block
conjugacy classes with a preimage $y$ under the $n$th power map satisfying
`CentralResidual B S y`. Thus $y$ lies in the semisimple support, has
nonidentity unipotent orbit and has scalar semisimple part. The function
`rep` chooses one such preimage. Its $n$th powers represent distinct classes
and exhaust the image by construction.

For $r>1$, `KPMezoAssumptionOne` and one block, consider a family of rational
lifts of powers with distinct projected classes. Suppose there is a nonzero
measure on each centralizer quotient whose orbital pushforward is finite on
compact sets. If the weighted sum of orbital integrals vanishes for every
anti-genuine `IsCoverTestFunction`, `powerOrbitVanishing_of_smooth` gives
`PowerOrbitVanishing` with the same measures. Indeed `powerOrbitFamily`
provides the good orbits and compact finiteness, so their weighted sum has a
kernel closed under dominated limits by `orbitalKernel`. The matrix projection
is an open continuous surjection with fibres the translates by the coefficient
group. The scheme projection is a finite central covering of the smooth general
linear group. Hence `kpTraceAntiGenuine.mem_of_smooth` applies to this kernel.

`centralVanishing_of_smooth` specializes the argument to the above index with
coefficients $b(i)-a([\operatorname{rep}(i)])$. The image description gives
the covering condition of `CentralVanishing`, so this supplies the central
input to `CoefficientDescent.nontrivialComparison_of_vanishing` conditional on
the stated smooth identity and measure hypotheses. These are internal reductions
of the coefficient comparison in `KPLeviUnipotentComparison`.
