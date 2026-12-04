# Weighted theta integration and unfolding

Let `F` be a number field and `A` a finite-dimensional `F`-algebra. Write `G`
for the unit group scheme of `A` in the basis `Module.finBasis F A`, `H` for
the norm-one subgroup `normOneSubgroup F G` of the adelic points, `μ` for
Haar measure on `H`, and `G(F)` for the rational points, embedded in `H` by
`rationalNormOne`. Fix a `DivisionDomain` `D`: a Borel fundamental domain
`D.set` for the principal lattice in `H` whose closure is compact. Write
`ν = D.measure` for `μ` restricted to `D.set`, and `a_t = divisionRay F A t`
for the central scalar point with parameter `t ∈ ℝ`. Weights are functions
`a, b : H → ℂ`.

## Definitions

* `weightedTheta F A D Φ a b t` is the integral over `D.set × D.set`, for
  `ν × ν`, of `a(x) b(y) · divisionTheta F A Φ x (y a_t)`. This is the
  nonzero theta kernel `Σ_(γ ∈ G(F)) Φ(x⁻¹ γ y a_t)` weighted by the two
  functions.
* `weightPeriod F A D a b = (∫ a dν)(∫ b dν)`, the factor that multiplies
  each zero term in Poisson summation.
* `weightMass F A D a b = (∫ ‖a‖ dν)(∫ ‖b‖ dν)`, the product of the two
  `L¹` norms on the transversal; `weightMass_nonneg` records `0 ≤` it.
* `slicedTest F A Φ t h = Φ(h a_t)`, the test on the scalar slice `t`, read
  in the adelic algebra through `adelicUnitEquiv`.
* `slicedCoefficient F A D a b h = ∫ a(x) b(x h) dν(x)`, the paired quotient
  coefficient on `H`.

## Unfolding over the transversal

The countability of the principal lattice follows from its discreteness
(`isDiscrete_rationalNormOneSubgroup`). The private lemmas `lintegral_unfold`
and `integral_unfold` rewrite a Haar integral over `H` as
`∫_(D.set) Σ_(γ ∈ G(F)) f(γ y) dν(y)`, for measurable `f` with values in
`[0, ∞]`, and for measurable integrable complex `f`. They use
`IsFundamentalDomain.lintegral_eq_tsum''` and `integral_eq_tsum''`,
interchange sum and integral (`lintegral_tsum`, `integral_tsum`), and
reindex the lattice by `rationalLatticeEquiv`.

## Measurability and bounds

Each theta term is a continuous function of `(t, x, y)` because the unit
test `Φ ∘ adelicUnitEquiv` is continuous whenever `rowTest F A Φ` is. The
countable sums `divisionTheta` and `divisionThetaNorm` are therefore
strongly measurable (`StronglyMeasurable.tsum`), and
`measurable_weightedTheta` follows by integrating out the two quotient
variables. `measurable_slicedZeta` gives joint measurability in `(t, h)` of
`slicedTest · slicedCoefficient`.

Assume that `a` and `b` are measurable and `ν`-integrable, and that
`divisionThetaNorm F A Φ x (y a_t) ≤ K` for all `x, y ∈ D.set`. Then the
integral of `‖a(x) b(y)‖ · divisionThetaNorm F A Φ x (y a_t)` for `ν × ν`
is at most `K · weightMass F A D a b`. The proof uses the product formula
for the integral of `‖a(x)‖ ‖b(y)‖` and the fact that `ν × ν`-almost every
pair lies in `D.set × D.set`. Because `enorm_divisionTheta_le` bounds the
complex sum by the sum of norms, the weighted kernel of `weightedTheta` is
`ν × ν`-integrable with the same bound.

## The scalar slice

Assume further that `b(γ y) = b(y)` for all `γ ∈ G(F)` and `y ∈ H`, and the
uniform bound above for a fixed `t`. Then `slicedZeta_unfold` states three
facts:

1. `h ↦ slicedTest F A Φ t h · slicedCoefficient F A D a b h` is
   `μ`-integrable;
2. its `μ`-integral is `weightedTheta F A D Φ a b t`;
3. the integral of its norm is at most `K · weightMass F A D a b`.

The proof writes the integrand as the `ν`-integral in `x` of
`Φ(h a_t) a(x) b(x h)` and works with this function of `(x, h)` for
`ν × μ`. For fixed `x`, left invariance of `μ` substitutes `h = x⁻¹ y`.
Unfolding `y` over the translates `γ D.set` turns the Haar integral into a
`ν`-integral of a lattice sum. Since `b` is invariant under the lattice,
that sum is `a(x) b(y) Σ_γ Φ(x⁻¹ γ y a_t)` (`slicedProduct_norm_unfold`,
`slicedProduct_integral_unfold`). The nonnegative version and the bound
above prove integrability for `ν × μ`. Fubini then gives the identity with
`weightedTheta`, and the triangle inequality gives the bound.

## Theta bounds and Poisson summation

From here on `A` is nontrivial, central simple, and every nonzero element
is a unit (the hypothesis `hdiv`). Write `λ = divisionRate F A` and `n` for
the reduced degree. Let `Φ` have a dominated row test, and let
`r > λ n`. `divisionDomain_thetaBound` applies `divisionThetaNorm_ray_bound`
to the compact closure of `D.set`. It gives one constant `K ≥ 0` with
`divisionThetaNorm F A Φ x (y a_t) ≤ K exp(-r t)` for all
`x, y ∈ D.set` and all `t`. With the previous bounds this gives
`weightedTheta_bound`: `‖weightedTheta F A D Φ a b t‖ ≤ K' exp(-r t)` with
`K' = K · weightMass F A D a b`.

For a Schwartz–Bruhat `Φ`, `weightedTheta_poisson` states

`weightedTheta Φ a b t + weightPeriod a b · Φ(0)
  = exp(-λ n t) · (weightedTheta (fourier Φ) b a (-t) + weightPeriod a b · (fourier Φ)(0))`.

Here `weightedTheta F A D` and `weightPeriod F A D` are abbreviated. The
proof multiplies `divisionTheta_ray_poisson` by `a(x) b(y)` and integrates
for `ν × ν`. Both theta kernels are integrable by the bounds above, applied
to `Φ` and its Fourier transform (`rowTest_properties`,
`rowTest_fourier_properties`). The two quotient variables are then
exchanged by `integral_prod_swap`. The zero terms integrate to
`weightPeriod F A D a b` times the values at `0`.

## Instance path

The module locally removes the instance
`Module.FaithfullyFlat.instOfNontrivialOfFree`. Under `Nontrivial A` that
instance gives a second proof of `Module.Free F A`, and hence a second
elaboration of `FiniteAlgebraUnits.groupScheme (Module.finBasis F A)`. The
two elaborations are definitionally equal, but the group scheme is
reducible, so unifying them unfolds its construction. The removal keeps
the instance path of the definitions this module uses. It does not
affect importing modules.

## Sources

The derivation applies the division-algebra lattice calculation of Weil,
*Basic Number Theory*, 2nd ed. (1973), Chapter XI §2, printed pp. 203–206
(PDF pp. 220–223), to the coefficient integral in Godement–Jacquet,
*Zeta Functions of Simple Algebras* (1972), (13.1)–(13.7), printed pp.
176–179 (PDF pp. 186–189). The retained sources are
`weil-1973-basic-number-theory`, SHA-256
`32fff78f8ccc5d6378907941e26746c34e20fc3adf5096508844cfe8a301e33b`, and
`godement-jacquet-1972-zeta-simple-algebras`, SHA-256
`86a8900900504adeb5757a04b5bb8a8754e6ef00b0fff49754096d371f59d568`.
