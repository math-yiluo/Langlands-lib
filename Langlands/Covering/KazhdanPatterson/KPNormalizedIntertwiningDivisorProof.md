# Agreement of normalized intertwining operators on root divisors

`Langlands.KazhdanPatterson.kpNormalizedIntertwiningDivisor` proves
`KPNormalizedIntertwiningDivisorStatement`. Fix a covolume-one additive Haar measure
and a normalized intertwining family `N` for the Kazhdan–Patterson cover. For a
positive root `α = (i, j)` with root character `χ`, suppose `ν` lies in the strip
and `χ ‖·‖^{n(νᵢ − νⱼ)} = 1`. Then for every permutation `w` and every flat
family `F` through an admissible section,

`N (w * Equiv.swap i j) (F ν) = N w (F ν)`.

The proof applies `kpNormalizedIntertwiningDivisorStatement_of_inputs` to
`kpNormalizedIntertwiningSimpleDivisor` and `kpNormalizedIntertwiningCocycle`.
The first theorem says that a simple reflection fixes a flat value on its
divisor. Near the centre of the strip, the reduction conjugates `α` to a
simple root. The cocycle theorem identifies the intermediate value with a
flat value for the conjugated character and allows the simple reflection to
be removed from the product.

On the divisor, `λᵢ + Re νᵢ = λⱼ + Re νⱼ`. Thus subtracting `λ + Re ν` from `ν`
gives a central point without changing `νᵢ − νⱼ`. The reduction applies the
identity theorem along the complex line from this point to `ν`, extending
the equality throughout the part of the divisor in the strip.
