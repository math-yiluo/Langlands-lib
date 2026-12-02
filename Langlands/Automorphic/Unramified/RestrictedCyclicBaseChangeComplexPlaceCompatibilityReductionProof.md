# The pair L-function reduction of restricted cyclic base change at complex places

The theorem `restrictedCyclicBaseChangeComplexPlaceCompatibilityReduction` in
`Langlands.Automorphic.Unramified.RestrictedCyclicBaseChangeComplexPlaceCompatibilityReductionProof`
proves `RestrictedCyclicBaseChangeComplexPlaceCompatibilityReductionStatement.{uF, uE, uV, uW}`.
Its hypotheses are pair-family archimedean gamma order comparison, cofinite Hecke-pair
matching, complex parameter stability, weight isolation, unlinkedness over each of the
two fields, and recovery from the two exponent multisets. It gives the parameter
equivalence for the cuspidal singleton over `F` and its unitary isobaric weak base
change over `E`. [Statement and provenance](RestrictedCyclicBaseChangeComplexPlaceCompatibilityReductionStatement.md)

## Proof

Write `ℓ = [E : F]`. Both fields are totally complex because `F` is CM. Choose a complex
parameter list of the lower cuspidal realization `S` at every place of `F` using
`cuspidalArchimedeanParameterExistenceTC`. Over `E`, enumerate the constituent multiset
of `D` as a list, retaining repetitions, choose a cuspidal representative of each
entry and choose its complex parameters by the same theorem. Concatenating the
constituent lists at a place gives an aggregate parameter of `D` there.

Choose a Hecke character `κ` with kernel the image of the idele-class norm by
`HeckeCharacter.cyclicNormKernelCharacter`. The local norm at each complex place
above a place of `F` takes an embedded unit back to the original unit, since the
local degree is one. Compatibility of the idele norm with a single-place inclusion
then makes `κ` trivial on the units at each infinite place. Decomposing an infinite
idele as a product of those inclusions gives triviality at infinity for every
power of `κ`.

Fix a complex place `v` of `F` and a threshold `N`. Assign `N` at the chosen embedding
at `v` and `2N` at the chosen embedding at each other place, with opposite values at
the conjugate embeddings. `cmUnramifiedInfinityRealization` realizes a positive
integer multiple `m` of this anticyclotomic infinity type by a Hecke character `μ`.
On `ℂˣ`, the character with exponents `p, -p` is `(z / |z|)^(2p)`, so the parameters
of `μ` have exponent zero and weights `2mN` at `v` and `4mN` elsewhere. The norm
pullback `μ ∘ N_{E/F}` has parameter `normParameter u w' (d u)` at each place `w'`
above `u`, where `d u` is the chosen parameter of `μ`. This uses
`hasComplexPlaceParameter_comp_ideleClassNorm` and accounts for the two choices of
complex coordinate.

Build the pair of `S` with the rank-one realization of `μ`, and pair each constituent
of `D` with the rank-one realization of the norm pullback. The setups include
cuspidal contragredients, irreducible admissible presentations, and the standard
global additive character with its local data. `exists_engineInputs_tc` supplies
the engine inputs using `cuspidalPairGlobalFunctionalEquationTC`. Apply the Hecke-pair
matching hypothesis to the `ℓ` copies of the lower pair twisted by `κ^j` and the
upper family. Triviality of `κ^j` at infinity lets the gamma order hypothesis compare
the sum of `ℓ` copies of the lower archimedean order with the sum of the upper orders.

For each pair the archimedean L-factors are products over complex places.
`complexPlaceContragredientParameterReduction` identifies the dual lists up to
permutation with the inverse character data, and `complexPairLFactor_perm` makes
these permutations immaterial. The archimedean epsilon factor is holomorphic and
nowhere zero, so the order of the gamma factor is the sum of the orders of the
local `complexTwistGammaQuotient` factors. The quotient is multiplicative in
concatenation of parameter lists and invariant under simultaneous conjugation of
the list and the twisting character, since the complex gamma blocks use the
absolute value of the weight.

The sum of archimedean local degrees shows that there are `ℓ` places over each
complex place of `F`. Combine their enumerations with the fibers of restriction
to index all complex places of `E`. Reindex the gamma order comparison over those
fibers and use simultaneous conjugation to read the upper parameters and the norm
pullback in the lower coordinate. The two list families for weight isolation are
then `ℓ` copies of the lower list at each place and the concatenation of the
transported aggregate lists over that place.

Weight isolation gives permutations of the `z`-exponent lists at `v` and of the
`z̄`-exponent lists there. Fix a place `w` over `v`. Stability makes every
transported upper list over `v` a permutation of the transported list at `w`.
Both exponent comparisons now involve `ℓ` copies of the respective lists.
In each comparison, pass to multisets and cancel `ℓ` by `nsmul_right_injective`,
using its positivity. The unitary central character makes `S` unitarizable, hence
its singleton is unitary. Unlinkedness applies to this singleton and to `D`, and transport
preserves unlinkedness by interchanging the two exponent differences in the
conjugated case. Recovery therefore gives a permutation between the lower list
and the transported list at `w`.

For an arbitrary list on the lower side, cuspidal parameter uniqueness gives a
permutation with the chosen lower list. Transport commutes with permutation and
is an involution, giving the required upper parameter. Conversely, stability
applied at `w` with itself compares any given upper parameter with the chosen
one after transport. Involutivity and the recovered permutation give the
required lower parameter.
