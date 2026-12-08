# Refining the blocks of an archimedean normalized operator: the reduction

Module
`Langlands.Representation.NormalizedIntertwining.Archimedean.RefinedIntertwiningAtPointReduction`.
Its final theorem is

`refinedIntertwiningAtPoint_of : ProductParameterStatement → RefinedPullbackStatement →
RefinedIntertwiningAtPointStatement`,

all in the namespace `Langlands.NormalizedIntertwining.Archimedean`. The conclusion is the
pointwise compatibility of Mœglin–Waldspurger's normalized operators with induction in stages
(module `Archimedean.RefinedIntertwiningAtPoint`; MW 1989, §I.11, printed p. 641, and §I.2 (5),
printed p. 609). The two premises are stated in the module
`Archimedean.RefinedIntertwiningInputs`: the Langlands parameters of irreducible products, and
the pullback of meromorphic families along induction in stages. The module proves the
implication; it does not prove the premises. Values at a point are compared with the identity
theorem for meromorphic families, `MeromorphicFamily.cross_eq_of_eqOn_open` (module
`Archimedean.CrossIdentity`).

Notation: `π` is a family of blocks on `B`, `δ`, `v` the presentations
`π_i ≅ δ_{i,1}[v_{i,1}] × ⋯`, `D` the flattened blocks on `B.flatten C`, `t s` the refined
parameter (`refinedParameter B C v s`, `s_i + v_{i,j}` at `(i, j)`) and
`τ = refinedPermutation B C σ`.

## Elementary facts

- `inv_smul_eq_inv_smul_iff`: for nonzero `a`, `b`, `a⁻¹ • x = b⁻¹ • y ↔ a • y = b • x`; this
  compares values `den⁻¹ • num` of two presentations.
- `inversionCone_nonempty`, `isOpen_inversionCone`: the points with `c < Re(s_i − s_j)` at
  every inversion `(i, j)` of `σ` form a nonempty open set.
- `isIntertwiningIntegral_unique`: two maps that both are the standard intertwining integral at
  `s` are equal.
- `unnormalizedPresentations_cleared_eq`: two presentations `P₀`, `P₁` of `M(σ, π, ·)` for one Haar
  measure satisfy `P₀.den s • P₁.num s = P₁.den s • P₀.num s` for every `s`. On a common
  convergence cone both are regular with value the intertwining integral;
  the identity theorem in `TemperedStrictTransfer` extends the equality from that cone.

## Uniqueness of normalized values

- `normalizingNumerator_congr_perm`, `normalizingDenominator_congr_perm`: the factors of
  `r(σ, π, ·)` do not change when each Langlands parameter is reordered, given that the pair
  `L`- and `ε`-factors do not depend on the order of the blocks.
- `normalizedPresentation_cross_eq`: two normalized presentations `P`, `Q` of `N(σ, π, ·)` satisfy
  `P.den s • Q.num s = Q.den s • P.num s` for every `s`, when the Langlands parameters of each
  `π_i` are unique up to reordering and the pair `L`-factors have no poles far to the right. With
  `n` the normalizing numerator and `P₀`, `Q₀` the underlying unnormalized presentations, the
  equality holds after multiplication by `h = n · P₀.den · Q₀.den`, by
  `unnormalizedPresentations_cleared_eq`; `h` is nonzero at a point far in the convergence cone, so
  `MeromorphicFamily.cross_eq_of_eqOn_open` on the open set `{h ≠ 0}` gives the equality
  everywhere.

## Normalizing factors of refined blocks

- `prod_refinedPermutationInversions`: a product over the inversions of `τ` is the product over
  the inversions `(i, j)` of `σ` and over all pairs of a refined block of `π_i` and one of `π_j`
  (by `refinedInversionEquiv`).
- `pairKernelProduct ℓ xs ys z = ∏_{x ∈ xs} ∏_{y ∈ ys} ℓ x y z`, with `pairKernelProduct_perm`
  (reordering), `pairKernelProduct_flatten` (concatenations) and `pairKernelProduct_map` (twists
  of the blocks shifting the variable).
- `refined_pairDenominator_prod`: if the pair `L`-denominators `L(z, xs × ys^∨)⁻¹` are
  `pairKernelProduct ℓ xs ys z` for a kernel with `ℓ (tw u x) (tw u' y) z = ℓ x y (z + u − u')`,
  and the parameter `ds i` of `π_i` is a reordering of the concatenation of the twisted parameters
  `(dsD (i, j)).map (tw v_{i,j})` of its refined blocks, then for every `w` the product over the
  inversions of `τ` of the pair `L`-denominators of `D` at `w + (t s)_k − (t s)_l` equals the
  product over the inversions of `σ` of those of `π` at `w + s_i − s_j`. Hence
  `normalizingNumerator_refined` (`w = 1`) and `lDenominatorPart_refined` (`w = 0`).
- `normalizingDenominator_eq_mul`: the denominator of the normalizing factor is the product of its
  `L`-part `lDenominatorPart` and its `ε`-part `epsilonPart`; the `ε`-part is never zero
  (`epsilonPart_ne_zero`) and is entire when the pair `ε`-factors are
  (`epsilonPart_differentiable`).

The `ε`-parts of `σ, π` and of `τ, D` are not compared: their quotient is a nonzero scalar at
each point, which the reduction absorbs into `T₂`.

## Pulling normalized presentations back

- `MeromorphicFamily.rescale P E E'`: the family with denominator `E' · P.den` and numerators
  `E • P.num`, for entire `E`, `E'` with `E'` without zeros.
- `exists_pulledBack_normalized`: given a normalized presentation `P'` of `N(τ, D, ·)` regular at
  `t s₀`, the pullbacks `P` of `P'` and `P₀` of its unnormalized presentation `P'₀` (regular
  somewhere on the image of `t` by `exists_refinedChamber_bound`) satisfy, after applying the
  injective map `T₂ s`, the relation
  `(n_σ(s) · P₀.den s) • P.num s = (P.den s · L_σ(s) · E_τ(t s)) • P₀.num s`, where `n_σ`, `L_σ`
  are the numerator and `L`-part of the normalizing factor of `σ, π` and `E_τ` is the `ε`-part of
  `τ, D`. Then `Q = P.rescale E_σ (E_τ ∘ t)` is a normalized presentation of `N(σ, π, ·)`,
  regular at `s₀`, and `T₂ s₀ (Q(s₀) f) = κ • P'(t s₀) (T₁ s₀ f)` with
  `κ = E_σ(s₀) / E_τ(t s₀) ≠ 0`.

## The reduction

`refinedIntertwiningAtPointFor_of S` proves `RefinedIntertwiningAtPointFor F S` from
`ProductParameterFor F S tw` and `RefinedPullbackFor F`, for a
kernel `ℓ` of the pair `L`-denominators as above, pair `L`- and `ε`-factors that do not depend on
the order of the blocks, pair `L`-factors without poles far to the right, and entire pair
`ε`-factors. From a normalized presentation of `N(τ, D, ·)` regular at `t`, it takes Langlands
parameters `dsD` of `D`, applies `ProductParameterFor` to each `π_i` with the parameters
`dsD (i, j)` of its refined blocks to get parameters `ds` of `π` and their uniqueness up to
reordering, and obtains a normalized presentation of `N(σ, π, ·)` regular at `s` by
`exists_pulledBack_normalized`. For values `A` of `N(σ, π, ·)` at `s` and `A'` of `N(τ, D, ·)` at
`t`, it pulls back the presentation of `A'`; by `normalizedPresentation_cross_eq` its value at `s`
is `A`, so `A' ∘ T₁ s = κ⁻¹ • T₂ s ∘ A`, and `T₁ s`, `κ⁻¹ • T₂ s` are the required bijective maps
of `(𝔤, K)`-modules (`bijective_smul_linearMap`).

For the real and complex systems the kernels are `realPairKernel x y z`, the product of the
`L`-denominators of the blocks of `x ⊗ y^∨` (`RealBlock.tensor` with `dualBlock`), and
`complexPairKernel x y z`, the `L`-denominator of the character `x y^{-1}`. The identities
`realPairLFactor_denominator_eq_kernel` and `complexPairLFactor_denominator_eq_kernel` unfold the
pair `L`-factors as products over all pairs of blocks, and `realPairKernel_twist`,
`complexPairKernel_twist` check that the Gamma shifts of all blocks of `x ⊗ y^∨` move by `u − u'`
under the twists. The order independence is `realPairLFactor_perm`, `realPairEpsilon_perm`,
`complexPairLFactor_perm` and `complexPairEpsilon_perm`; the absence of poles far to the right
is `realPairLFactor_denominator_ne_zero` and `complexPairLFactor_denominator_ne_zero` (module
`Langlands.Automorphic.AssociatedGammaCuspidalEquation`); the `ε`-factors are entire by
`realPairEpsilon_differentiable` and `complexPairEpsilon_differentiable`.
`refinedIntertwiningAtPoint_of` combines the two cases.

- C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS 22 (1989),
  §I.2 (5), printed p. 609, and §I.11, printed p. 641
  (`moeglin-waldspurger-1989-residual-spectrum`, PDF page = printed page − 603).
