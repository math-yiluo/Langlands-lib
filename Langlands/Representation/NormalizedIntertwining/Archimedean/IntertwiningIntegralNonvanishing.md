# Nonvanishing of convergent intertwining integrals

## Statements

Let `F` be a field with `[RCLike F]`, `B : BlockShape N` a block shape of `N`, `π : Blocks F B` a family of blocks, `σ` a permutation of the blocks and `s : Fin B.length → ℂ`. Let `A : InducedMap π s (permutedBlocks σ π) (permutedParameter σ s)` and let `μ` be an additive Haar measure on `F`, where `F` carries a measurable structure with `[MeasurableSpace F] [BorelSpace F]`. The hypothesis `IsIntertwiningIntegral μ σ π s A` (from `Basic`) says: for every `K`-finite `f ∈ I(π, s)` and every `g ∈ GL_N(F)`, the integral `∫ f(w_σ⁻¹ n(x) g) dx` over the inversion coordinates `x` of `N_σ` (each with the measure `μ`) converges absolutely and equals `(A f)(g)`.

No blocks are assumed irreducible, tempered or admissible, and no condition on `s` is assumed: wherever the defining integral converges, the operator it defines is nonzero unless `I(π, s)` has no nonzero `K`-finite vector.

- **`flagRange F B`.** The range of the flag coordinates (`flagCoordinate`, from `FlagMultipliers`) on the unitary group: the set of points `(flagCoordinate B α X)_α ∈ ℝ^{FlagIndex B}` for `X ∈ Matrix.unitaryGroup (Fin N) F`. `isCompact_flagRange`: it is compact, as the continuous image of the unitary group, which is compact by `Langlands.Global.isCompact_unitaryMatrix`.
- **`LeviTensor.CompactFactor.continuous_comp`.** For a smooth compact Iwasawa factor `κ : LeviTensor.CompactFactor F N` (from `LeviIwasawa`) and a continuous map `φ : X → GL_N(F)`, the map `x ↦ κ(φ x)` is continuous.
- **`eq_zero_of_isIntertwiningIntegral_of_eq_zero`.** Let `κ : LeviTensor.CompactFactor F N`. If `IsIntertwiningIntegral μ σ π s A` and `A = 0`, then every `f : inducedKFinite π s` is zero.
- **`isIntertwiningIntegral_ne_zero`.** Under the same hypotheses on `κ`, `μ` and `A`, if `inducedKFinite π s` has a nonzero element `f`, then `A ≠ 0`.
- **`real_isIntertwiningIntegral_ne_zero`** (`F = ℝ`, with `κ = LeviTensor.realCompactFactor N`) and **`complex_isIntertwiningIntegral_ne_zero`** (`F = ℂ`, with `κ = LeviTensor.complexCompactFactor N`). If `IsIntertwiningIntegral μ σ π s A` holds and `inducedKFinite π s` has a nonzero element, then `A ≠ 0`. Here `ℝ` and `ℂ` carry their Borel σ-algebras.

## Proof

Fix `f` and a point `h ∈ GL_N(F)`; we show `f(h) = 0`. Let `Y = (InversionCoordinates B σ → F)`. The index type `InversionCoordinates B σ` (module `Basic` of `NormalizedIntertwining`) has one position for each matrix entry of each inverted block of `N_σ`, so an inverted pair of blocks of sizes `p` and `q` contributes `p q` coordinates. Let `ν = Measure.pi (fun _ => μ)` be the product of copies of `μ` over these positions. For `x ∈ Y`, put `g = (w_σ⁻¹ n(0))⁻¹ h`, `G(x) = w_σ⁻¹ n(x) g` and `H(x) = f(G(x))`. Then `G(0) = h`.

1. **The compact space.** Let `K_flag = flagRange F B`, compact by `isCompact_flagRange`. Its coordinate functions `c_α` are continuous and separate points.
2. **The cell map.** `Ψ(x)` is the point of `K_flag` given by the flag coordinates of `κ(G(x))`. It is continuous by `continuous_inversionIntegralArgument` (from `SingletonSphericalIntegral`), `continuous_comp` and `continuous_flagCoordinate`. It is injective. If `Ψ(x) = Ψ(x')`, then `κ(G x)` and `κ(G x')` have the same flag Gram matrices (`flagGram_eq_of_flagCoordinate_eq`). So `G(x') G(x)⁻¹ ∈ P_B` (`mul_inv_mem_parabolic_of_flagGram_eq`). This element equals `(w_σ⁻¹ n(x')) (w_σ⁻¹ n(x))⁻¹`, so `eq_of_mem_parabolic_weyl_inversionRadical` gives `x' = x`.
3. **Moments.** For every complex polynomial `P` in the flag coordinates, `flagPolynomial κ B P · f` is again a `K`-finite vector of `I(π, s)` (`flagPolynomial_mul_mem_inducedKFinite`). Its defining integral at `g` is `∫ H(x) P(c(Ψ x)) dν`, and it equals the value at `g` of `A` applied to that vector, which is `0` because `A = 0`.
4. **Conclusion.** `H` is integrable by the convergence part of `IsIntertwiningIntegral`. The vanishing moments and `ae_eq_zero_of_integral_mul_polynomial_eq_zero` (from `ComplexSingletonNonvanishing`, applied to the Polish space `Y` with `ρ = ν`) give `H = 0` `ν`-almost everywhere. `H` is continuous, since `f` is smooth, and `ν` is a product of Haar measures, so it charges every nonempty open set. Hence `H = 0` everywhere (`Continuous.ae_eq_iff_eq`), and in particular `f(h) = H(0) = 0`.

The corollaries follow directly. Over `ℝ` and `ℂ` the compact factors are the signed orthogonal part (`LeviTensor.realCompactFactor`) and the unitary Iwasawa factor (`LeviTensor.complexCompactFactor`).

## Source

Mœglin and Waldspurger, §I.1, p. 607, fix the self-dual Haar measure, introduce the meromorphic intertwining operator `M(σ, π, ·) : I(π, s) → I(σπ, σs)` and its normalization `N = r⁻¹ M`, and state property (2). They prove (2) on pp. 608–609. The explicit integral `∫ f(w_σ⁻¹ n(x) g) dx` and its absolute convergence are not taken from the article: they are the hypothesis `IsIntertwiningIntegral` (declaration `Langlands.NormalizedIntertwining.Archimedean.IsIntertwiningIntegral`, module `Basic`), at a single point `s` and for any additive Haar measure `μ`. The result here is derived: an operator given by this integral is nonzero whenever `I(π, s)` has a nonzero `K`-finite vector, for blocks of any size over `ℝ` or `ℂ`. The article neither states it nor follows this argument. [Mœglin–Waldspurger, Le spectre résiduel de GL(n), Ann. Sci. ÉNS 22 (1989), §I.1, pp. 607–609](https://www.numdam.org/articles/10.24033/asens.1595/)
