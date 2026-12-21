# The infinite splitting on idelic determinant powers

Let the matrix size be $r+1$ with $r>0$, and suppose `KPMezoAssumptionOne n (r+1) c` holds. In the KP cover, `idelePower` is the preimage of the idelic determinant powers. The map `powerInfiniteProjection` takes such a lift to the infinite component of its projection. Its kernel `finiteIdelePower` includes the central kernel of the covering map.

The construction refines `KPTraceInfiniteSection` for use with the commuting product criterion in `KPLeviCoefficientProduct`. For $n>2$, the primitive root rules out real places. At each infinite place `mem_powMonoidHom_range_of_isTotallyComplex` gives an $n$th root of a local unit. The product identification `MulEquiv.piUnits` combines these roots to prove `infiniteIdele_root`. In the remaining degrees, coprimality with two forces $n=1$.

The determinant of an infinite matrix embedded adelically is the infinite idele inclusion of its determinant, so `traceInfiniteMap` lands in `idelePower`. Restricting its codomain yields a continuous homomorphic section `infinitePowerLift`. It commutes with `finiteIdelePower` by `traceInfiniteMap_commute`. In `split_idelePower` one removes the lift of the infinite projection on the left, leaving an element of the kernel.
