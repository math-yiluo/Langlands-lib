# Regular projections for finite components of cuspidal realizations

Let $C$ be adelic trace cover data of rank $r+1$ with $r>0$. Suppose $v$ is finite and $|n|_v=1$. `KPTraceCoverData.regularModel` proves `RegularModelStatement`. There is a choice of component data at $v$ such that `modelWeight` has `HasRegularProjection` for every split-centre-trivial cuspidal index whose realization contains a nonzero vector fixed by the local integral group at $v$.

The component supplies the local cover coordinates, splitting and measures. In `modelWeight` the ordinary distribution comes from the local representation of the cuspidal index itself.

## Proof

The twisted presentation of the cocycle agrees pointwise with the finite-place cocycle at parameter $c$. Extensionality identifies the two cocycles, so `exists_kpFinitePlaceNormalizedIntegralSplitData` supplies normalized splitting data in the required coordinates. Replace the splitting in a component with trivial central character by this one. This choice is independent of the cuspidal index.

The integral subgroup identifies with the spherical subgroup in the canonical $p$-adic coordinates. Since the images of the intertwiners from `kpLinearLocalObject` span the local restriction, the fixed-vector transfer using the unit of the spherical Hecke algebra gives a nonzero spherical vector in that object. The tame absolute value condition transfers to the completion and implies coprimality with the residue characteristic. Applying `symbolProjection` with the field isomorphism `kpTraceCompletion` gives the result.
