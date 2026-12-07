# Spherical integrals on the strict inversion chamber

Throughout, `F` is `ℝ` or `ℂ` (an `RCLike` field), `B` is a block shape of `N`, and for a block
permutation `σ` the signed Tits representative is `w_σ = weylRepresentative F B σ` and the
inversion radical is `n_σ(x) = inversionRadical F B σ x`, a unipotent matrix whose coordinates
`x` are indexed by `InversionCoordinates B σ` (the entries of the blocks inverted by `σ`).

## Definitions and statements

- `inversionIntegralArgument σ x g = w_σ⁻¹ · n_σ(x) · g`. This is the signed evaluation point of
  the Library's standard intertwining integral `IsIntertwiningIntegral μ σ π s A` (module
  `Langlands.Representation.NormalizedIntertwining.Archimedean.Basic`), which integrates
  `f(w_σ⁻¹ n_σ(x) g)` over the inversion coordinates `x`, each coordinate carrying the same
  arbitrary additive Haar measure `μ` on `F`.
- `continuous_inversionRadical σ`: the map `x ↦ n_σ(x)` from the coordinate space to `GL_N(F)`
  is continuous.
- `continuous_inversionIntegralArgument σ g`: for fixed `g`, the map
  `x ↦ inversionIntegralArgument σ x g` is continuous.
- `exists_measurePreserving_inversionArgument μ hlen`: let `F` carry its Borel σ-algebra, let
  `μ` be an additive Haar measure on `F`, and let `σ, τ` be block permutations whose lengths
  add, `ℓ(τσ) = ℓ(τ) + ℓ(σ)` (`permutationInversionCount`). Then there is a map
  `c : (coordinates of σ for B) × (coordinates of τ for σB) → (coordinates of τσ for B)`,
  measure preserving from the product of the two product measures of `μ` to the product
  measure of `μ`, such that for all `(x, y)` and `g`

  `inversionIntegralArgument (τσ) (c(x, y)) g =
     inversionIntegralArgument σ x (inversionIntegralArgument_{σB} τ y g)`,

  where the inner argument is taken for the permuted shape `σB = permutedShape B σ`.
- `isSingletonSphericalIntegral_real μ σ t ht` and `isSingletonSphericalIntegral_complex μ σ t ht`:
  let `μ` be an additive Haar measure on `ℝ`, respectively `ℂ`, let `σ` be a permutation of
  `Fin n` (a block permutation of the singleton shape) and let `t : Fin n → ℝ` satisfy
  `t_a − t_b > 0` for every inversion `(a, b)` of `σ`, that is `a < b` and `σ b < σ a`
  (`permutationInversions`). Then `IsSingletonSphericalIntegral μ σ t` holds.

`IsSingletonSphericalIntegral μ σ t` (module `Archimedean.SingletonSphericalSection`) says that
there is a constant `c > 0` such that for every `g ∈ GL_n(F)` the function
`x ↦ φ_t(w_σ⁻¹ n_σ(x) g)` is integrable for the product of the measures `μ` over the inversion
coordinates of `σ`, and its integral is `c · φ_{t∘σ⁻¹}(g)`. Here `φ_t = singletonSpherical t`
is the positive spherical section of the singleton induction from trivial characters with
real exponents `t`, which equals one on the maximal compact subgroup. So the two theorems give
absolute convergence of the spherical intertwining integral, with a positive scalar, for every
real exponent `t` that strictly decreases along the inversions of `σ`. The theorems concern
real exponents only.

## Proof

**The measure-preserving product.** `exists_inversionProduct` (module
`Archimedean.CocycleHaar`, for the σ-finite, translation- and negation-invariant measure `μ`)
gives a measure-preserving `c` with `n_{τσ}(c(x, y)) = w_τ n_σ(x) w_τ⁻¹ n_τ(y)`, where
`w_τ` and `n_τ` are taken for `σB`, and `weylRepresentative_mul_of_length_additive` (same
module) gives `w_{τσ} = w_τ w_σ`. Then
`w_{τσ}⁻¹ n_{τσ}(c(x, y)) g = w_σ⁻¹ n_σ(x) w_τ⁻¹ n_τ(y) g`, which is the displayed identity.

**Composition.** For the singleton shape, the permuted shape `σB` is again the singleton shape.
Suppose `IsSingletonSphericalIntegral μ σ t` holds with constant `C`,
`IsSingletonSphericalIntegral μ τ (t ∘ σ⁻¹)` holds with constant `D`, and the lengths add.
Write `g_y = inversionIntegralArgument τ y g`. By the identity above, the integrand for `τσ`
composed with `c` is `(x, y) ↦ φ_t(w_σ⁻¹ n_σ(x) g_y)`, a continuous positive function. For each
`y` its `x`-integral converges and equals `C φ_{t∘σ⁻¹}(g_y)` (hypothesis for `σ` at `g_y`). The
`y`-integral of the unscaled section `φ_{t∘σ⁻¹}(g_y)` converges with value
`D φ_{t∘(τσ)⁻¹}(g)` (hypothesis for `τ`, using `(t∘σ⁻¹)∘τ⁻¹ = t∘(τσ)⁻¹`), so the `y`-integral of
the `x`-slices `C φ_{t∘σ⁻¹}(g_y)` converges with value `C D φ_{t∘(τσ)⁻¹}(g)`. Since
the integrand is positive, the norm of each `x`-integral is the integral of the norm, so
`integrable_prod_iff'` gives integrability on the product. Transport along `c`
(`MeasurePreserving.map_eq`, `integral_map`) and Fubini (`integral_prod_symm`) give
integrability of the integrand for `τσ` and the value `C D φ_{t∘(τσ)⁻¹}(g)`.

**Induction on the length.** For `σ = 1` there are no inversion coordinates, `w_1 = 1` and
`n_1 = 1`, so the integral over the one-point space is `φ_t(g)` and the constant is `1`.
If `σ ≠ 1`, `PositiveSpherical.exists_descent` (module
`Langlands.Group.GL.PositiveIntertwiningSpherical`) gives an adjacent pair `j = i + 1` with
`σ j < σ i`. Let `τ = (i j)`. Then `σ = (στ)τ` with
`ℓ(σ) = ℓ(στ) + 1` and `ℓ(τ) = 1` (`permutationInversionCount_mul_simpleReflection`,
`permutationInversionCount_simpleReflection`, module `Langlands.Group.GL.InversionRoots`), so
the lengths add. The pair `(i, j)` is an inversion of `σ`, so `t_i − t_j > 0` and the adjacent
case gives `IsSingletonSphericalIntegral μ τ t`. By
`permutationInversions_mul_of_length_additive` (module
`Langlands.Group.GL.PermutationInversionComposition`), every inversion `(a, b)` of `στ`
transported by `τ⁻¹` is an inversion of `σ`, so `t ∘ τ⁻¹` is strict on the inversions of
`στ` and the induction hypothesis gives `IsSingletonSphericalIntegral μ (στ) (t ∘ τ⁻¹)`. The
composition step yields the case of `σ`.

The adjacent cases are `isSingletonSphericalIntegral_adjacent_real` and
`isSingletonSphericalIntegral_adjacent_complex` (module `Archimedean.SingletonSphericalSection`),
which hold for every adjacent pair `j = i + 1` and every `t` with `t_i − t_j > 0`.

## Sources

The integral studied here is the one of the Library predicate `IsIntertwiningIntegral`
(module `Archimedean.Basic`): the signed evaluation point `w_σ⁻¹ n_σ(x) g` and the product of
an arbitrary additive Haar measure on the inversion coordinates. C. Mœglin and
J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. École Norm. Sup. 22 (1989), §I.1,
printed p. 607, is the source for the block-permuting operator `M(σ, π, ·)`, its inversion
convention, and the self-dual Haar convention; that page leaves the integral formula implicit.
An explicit form of the underlying quotient integral is J. Arthur, *Intertwining operators and
residues I. Weighted characters*, J. Funct. Anal. 84 (1989), §1, (1.1), printed p. 26.

Background for the factorization: Arthur, same page, property (J2), records that the
intertwining integrals compose when the numbers of separating singular hyperplanes add, and
A. W. Knapp, *Representation Theory of Semisimple Groups: An Overview Based on Examples*
(1986), Chapter VII, §5, Lemma 7.3 and Proposition 7.4, printed pp. 177–178, factor unipotent
integrals and the spherical integral (Gindikin–Karpelevič formula) in the same way. Here the
factorization is proved directly in signed inversion coordinates, and only absolute convergence
with a positive scalar is derived; the module does not compute the Gindikin–Karpelevič scalar.
