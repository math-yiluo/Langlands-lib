# Singleton presentations on the strict inversion cone

Throughout, `F` is a field with `[RCLike F]` (in the applications `ℝ` or `ℂ`). `M(σ, π, s)` is the standard intertwining operator from `I(π, s)` to `I(σπ, σs)`. Its defining integral over the coordinates of `N_σ` is taken with the product of an additive Haar measure `μ` on `F` (`IsIntertwiningIntegral`, module `Archimedean.Basic`). Here `(σπ)_i = π_{σ⁻¹ i}` and `(σs)_i = s_{σ⁻¹ i}` (`permutedBlocks`, `permutedParameter`).

## Composition of families and of integrals

Two facts concern `MeromorphicFamily.compPermuted` (module `NormalizedComposition`). It composes a family `P` for `M(σ, π, ·)` with a family `Q` for `M(τ, σπ, ·)`. The composition needs admissibility of the blocks of `σπ` and a point `s` where `P` is regular at `s` and `Q` at `σs`.

- `MeromorphicFamily.compPermuted_value`: at every `t`, the value of the composite is `Q.value (σt) ∘ P.value t` (`HarishChandraPair.coefficientIntertwinersComp (P.value t) (Q.value (σt))`).
- `MeromorphicFamily.compPermuted_isRegularAt`: the composite is regular at every `t` where `P` is regular at `t` and `Q` at `σt`.

`IsIntertwiningIntegral.compPermuted` assumes `[MeasurableSpace F] [BorelSpace F]` and a length-additive product: `|inv(τσ)| = |inv(τ)| + |inv(σ)|` (`permutationInversionCount`). Suppose `A₁` is given at `s` by the integral of `σ` on `π`, and `A₂` at `σs` by the integral of `τ` on `σπ`. Suppose also that, for every compact-finite `f ∈ I(π, s)` and every `g`, the integrand `x ↦ f(w_{τσ}⁻¹ n(x) g)` of `τσ` (`inversionIntegralArgument`) is integrable. Then `A₂ ∘ A₁` is given at `s` by the integral of `τσ`.

The proof uses the measure-preserving coordinate map of `exists_measurePreserving_inversionArgument` (module `SingletonSphericalIntegral`). It identifies the product of the coordinate spaces of `σ` and `τ` with that of `τσ`, compatibly with the integrands. The assumed integrability transfers to the product space. Fubini's theorem (`integral_prod_symm`) then writes the integral of `τσ` as an iterated integral. The inner integral is `(A₁ f)(n_τ(y) g)` by the hypothesis on `A₁`, and the outer integral is `(A₂ (A₁ f))(g)` by the hypothesis on `A₂`.

## The spherical majorant

In this section `π` consists of blocks of size one (`Blocks F (singletons n)`). Each block comes with a character `χ_a` of `GL_1(F)` such that every compact-finite vector `v` of `π_a` satisfies `v(g) = χ_a(g) v(1)` (`hχ`). The norms are fixed by real numbers `r_a` with `‖χ_a(x)‖ = |x|_F^{r_a}` (`hnorm`), where `|·|_F` is the normalized absolute value (`normalizedDeterminantAbs F 1`).

- `norm_characterInducingMultiplier` (uses only `hnorm`): the inducing multiplier `characterInducingMultiplier χ s m` (module `CharacterBlockInduction`) has the norm of the inducing character `inducingCharacter` at the real exponents `Re s_a + r_a`.
- `exists_norm_le_singletonSpherical`: every compact-finite `f ∈ I(π, s)` satisfies `‖f(g)‖ ≤ M · singletonSpherical (Re s + r) g` for some constant `M` and all `g`. Here `singletonSpherical t` is the positive spherical section with real exponents `t` (module `SingletonSphericalSection`). The proof writes `g = u m k` (`exists_unipotent_mul_levi_mul_compact`, module `CompactLeviSlice`). It uses the transformation law `f(m k) = characterInducingMultiplier χ s m · f(k)` (`inducedKFinite_character_covariance`, module `CharacterBlockInduction`) and the value of the spherical section at `u m k` (`singletonSpherical_apply_iwasawa`). Then `M` is a bound of `|f|` on the compact group (`isCompact_unitaryCompact_set`, module `AdjacentPresentation`).
- `integrable_of_singletonSphericalIntegral` (with `[MeasurableSpace F] [BorelSpace F]`) assumes `IsSingletonSphericalIntegral μ σ (Re s + r)`: the positive spherical integral of `σ` converges at the exponents `Re s + r`. Under this hypothesis the integrand of `σ` of every compact-finite `f ∈ I(π, s)` is integrable at every `g`. The proof dominates that integrand by the majorant above.

`norm_realSingletonChar` and `norm_complexSingletonChar` supply `hnorm` with `r_a = Re e_a` for the determinant characters `realSingletonChar d` and `complexSingletonChar d` of real and complex character data `d` with exponents `e_a = (d a).exponent`. Over `ℝ` the absolute value is `|x|_ℝ = |x|`; over `ℂ` it is `|x|_ℂ = |x|²`, matching the exponent `2 e_a` of the Euclidean norm in the complex character data.

## Strict-cone presentations

`IsStrictConePresentation μ e σ π P` (with `[MeasurableSpace F]`, `e : Fin n → ℂ` and `σ` a permutation of the `n` blocks of `singletons n`) states the following about a family `P` for `M(σ, π, ·)`. At every `s` with `Re(s_i − s_j + e_i − e_j) > 0` for all inversions `(i, j)` of `σ`, `P` is regular and its value is given by the defining integral for `μ`.

`IsStrictConePresentation.isUnnormalizedPresentation`: such a family is an unnormalized presentation in the sense of `IsUnnormalizedPresentation`, with threshold `c = ∑_k |Re e_k|`. For an inversion `(i, j)`, `Re(e_j − e_i) ≤ |Re e_i| + |Re e_j| ≤ c`.

`exists_real_singleton_strictConePresentation` concerns the real case, for an additive Haar measure `μ` on `ℝ`. Its hypotheses: blocks `π` of size one, real character data `d`, admissibility of every block (`hadm`), the transformation law for `realSingletonChar d` (`hχ`), and membership of `g ↦ realSingletonChar d a g` in the space of `π_a` (`hχmem`). For every permutation `σ` of the blocks, the theorem gives a family `P` for `M(σ, π, ·)` with `IsStrictConePresentation μ (fun k => (d k).exponent) σ π P`. `exists_complex_singleton_strictConePresentation` is the same statement over `ℂ`, with complex character data and `complexSingletonChar d`.

`IsInversionProduct σ D` expresses that \(D(s)\) is a product over the inversions \((i,j)\) of \(\sigma\), with a factor \(d_{ij}(s_i-s_j)\) for each inversion. Each \(d_{ij}\) is entire on \(\mathbb C\) and nonzero as a function. The existence theorems with suffix `_with_denominator` give strict-cone presentations whose denominators satisfy this predicate.

The proof goes through a private induction over any class of data `(π, e)` with four properties. The class is stable under `π ↦ τπ`, `e ↦ e ∘ τ⁻¹`. Its blocks are admissible. Each of its members has adjacent half-plane presentations with a denominator given by a nonzero entire function of the exchanged coordinate difference. The integrands are integrable on the strict cone. The induction is on `|inv(σ)|`.

- For `σ = 1` the identity family works (`identityPresentation_isUnnormalized`, module `IdentityPresentation`). Its denominator is the empty product.
- Otherwise there is an adjacent descent `j = i + 1` with `σ(j) < σ(i)` (`PositiveSpherical.exists_descent`, module `Langlands.Group.GL.PositiveIntertwiningSpherical`). Put `τ = (i j)`, so `σ = (στ)τ` with `|inv(στ)| = |inv(σ)| − 1` (`permutationInversionCount_mul_simpleReflection`, module `Langlands.Group.GL.InversionRoots`).
- The inversion set of `σ` is the union of that of `τ` and the `τ⁻¹`-image of that of `στ` (`permutationInversions_mul_of_length_additive`, module `Langlands.Group.GL.PermutationInversionComposition`). So the strict cone of `σ` at `s` lies in the half-plane `Re(s_i − s_j + e_i − e_j) > 0` of `τ`, and `τs` lies in the strict cone of `στ` for the data `(τπ, e ∘ τ⁻¹)`.
- The adjacent presentation `P` of `τ` and the presentation `Q` of `στ` for `τπ` given by induction are composed at the base point `s₀,k = −k − e_k`, which lies in every strict cone. On the strict cone of `σ` the composite is regular, and its value is `Q.value (τs) ∘ P.value s`. By `IsIntertwiningIntegral.compPermuted` and the assumed integrability, that value is given by the integral of `(στ)τ = σ`.
- The composite denominator is `P.den s * Q.den (τs)`. The inversion `(i, j)` of `τ` uses the adjacent factor. An inversion transported from `(a, b)` of `στ` uses the factor of `Q` for `(a, b)`, since `(τs)_a − (τs)_b = s_{τ⁻¹a} − s_{τ⁻¹b}`. The disjoint union of inversion sets identifies this product with the product over the inversions of `σ`.

For the real and complex theorems, the class consists of the `(π, e)` for which there is character data `d` with `e_k = (d k).exponent` satisfying `hadm`, `hχ` and `hχmem`. Permuting the blocks permutes the data `d`. The adjacent presentations with their factors come from `exists_real_adjacentSingleton_strictPresentation_with_denominator` and `exists_complex_adjacentSingleton_strictPresentation_with_denominator` (module `SingletonStrictPresentation`). Integrability on the strict cone comes from `integrable_of_singletonSphericalIntegral` with `r_k = Re e_k`. Its spherical hypothesis is `isSingletonSphericalIntegral_real` or `isSingletonSphericalIntegral_complex` (module `SingletonSphericalIntegral`) at the exponents `t = Re s + Re e`. The condition `t_i − t_j > 0` on the inversions of `σ` is the strict-cone condition.

## Source

Mœglin–Waldspurger define the unnormalized operator `M(σ, π, s)` by its integral and the normalized operator `N = r⁻¹ M` on p. 607. On pp. 608–609 they use, for tempered blocks, the holomorphy and nonvanishing of the normalized operator when `Re(s_i − s_j) ≥ 0` on the inversions of `σ`. The present strict-cone presentation for singleton character data and an arbitrary additive Haar measure is not stated there. It is a derived input to the strictly ordered case of that property for principal series. [Mœglin–Waldspurger, §I.1, pp. 607–609](https://www.numdam.org/articles/10.24033/asens.1595/)
