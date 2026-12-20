# Reduction of lift existence to regular comparisons for radial kernels

`kpRadialRegularReduction` proves that `KPRadialRegularStatement` implies `KPSquareIntegrableLiftExistenceStatement`. The comparison is a hypothesis of this implication.

## The comparison hypothesis

Over a totally complex number field containing a primitive $n$th root of unity, take $n>1$, rank $r+1>1$, trace cover data and a complex local Haar measure. `KPTraceCoverData.RadialRegular` uses a finite family of distinct free places containing every finite place at which $n$ is a nonunit. There are two more distinct places with supercuspidal components of trivial scalar character and fixed Iwahori pairs. Consider a cuspidal index with unitary central character, trivial split center, spherical at infinity and having local integral fixed vectors away from these two families. The free and fixed components are realized up to the specified twists. The infinite kernels are the indicated radial powers and the initial kernel has nonzero trace.

At any further place, use a component to specify the local test coordinates. The desired `RegularTestComparison` is one sum identity for all matching pairs at the free places and all `RegularMatch` pairs at this further place. The two Iwahori pairs stay fixed. In the linear weight at the further place, `modelWeight` uses the local representation of the cuspidal index. The sum on the covering side uses natural multiplicities independent of the tests, with no extra scalar multiplying the linear side.

## Proof of the reduction

Take a finite family and a place $w$ outside it, with their union containing every place where $n$ is a nonunit. In `comparison_of_radial` choose two further tame places and apply `iwahoriAuxiliary`. Globalize the finite family and these two components by `kpRadialScaledComponents` using $w$ as the extra place. This supplies all the radial and local data, including a component at $w$ with a positive pair. Enlarge the free family by that component. Choose another tame place for the regular tests. The integral fixed vector there supplies `HasRegularProjection` through `regularModel`.

Apply the hypothesis. `removeSection` projects the regular test comparison. Cancel the fixed tests by `RegularAuxiliaryComparison.cancel` using their integrality and `twistedLinear_iwahoriPair`. Apply `removeRegularPlace` to the resulting comparison and `removePositivePlace` to eliminate the component at $w$. This gives the ordinary product comparison for the initial finite family.

To obtain `Paired` for a prescribed component, first take a family omitting its place and use that place as $w$. Then adjoin the prescribed component and use a fresh place as $w$. These two applications can use different globalizations and preserve the common components. The trivial twist now gives `Realizes`. Finally `kpAdelicComparisonReduction` transports this conclusion to the local existence statement with the prescribed central character.
