# The `λ`-adic Hecke trace on the Harris CM tower through Matsushima's formula

Module `Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzMatsushimaTrace`, namespace
`Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame`.

In R. E. Kottwitz, *On the λ-adic representations associated to some simple Shimura varieties*,
Invent. Math. 108 (1992), §5 starts on printed p. 661 with the alternating cohomological trace
of `f^∞ × Φ_v^j`. Base change and stable orbital matching give (5.2). Lemma 4.1 and the trace
formula (4.1) turn (5.2) into the automorphic trace of `f^p f_j f_∞` in (5.3), which (5.4)
regroups by the finite constituent `π_f` with weight `a(π_f)` (printed pp. 662–663). Lemma 4.2
expresses this weight using an automorphic multiplicity and an Euler–Poincaré characteristic
scaled by `N⁻¹` (printed pp. 660–661). Matsushima's cohomological decomposition in §1 (printed
p. 655) then gives the cohomological occurrence in Lemma 4.2.

This module transports a finite Hecke trace in a single degree through the supplied
λ-adic–Betti comparison and Matsushima equivalence. The Library defines
`cmHarrisTowerFixedHeckeLocalTrace` in `HarrisTaylorCMKottwitzHeckeTraceReduction`. At a prime
`p₀` where the level of `U` splits as `K_U = L_p × K^{p₀}`, this is the trace over `K_λ` of
`h ∘ f` on the `K_U`-fixed vectors `N^i_λ` of the `λ`-adic cohomology tower. Here
`f ∈ H(G(ℚ_{p₀}), L_p)` is a rational-valued spherical function acting through
`splitLocalHeckeAction`, and `h = ∑_{g ∈ s} c(g) [K_U g K_U]` (`levelHeckeCombination`) has
coefficients `c` in the coefficient field `K`.

The module `HarrisTaylorCMKottwitzEulerCharacteristicReduction` proves the dimension form of this
passage, `finrank_cmHarrisLambdaTowerHeckeMultiplicity_eq_card_mul`. This module proves the trace
form, `cmHarrisTowerFixedHeckeLocalTrace_eq_card_mul`, along the same chain of comparisons:
the `λ`-adic tower, the Betti tower over `K`, the complex Betti tower, and the direct sum of
`|I|` copies of `⨁_χ H^i(𝔤_ℂ, K∞; 𝒜_χ ⊗ W_{χ⁻¹})` given by Matsushima's formula
(`CMHarrisBettiTowerMatsushimaStatement`).

## The operator `h ∘ f` on fixed vectors

In this section `τ` is an algebra involution of a finite-dimensional `ℚ`-algebra, `G(𝔸_f)` is
`τ.FiniteAdelicPoints`, `K_c` is a compact open level, and `hsplit` states that `K_c` splits at
`p₀` as `L_p × K^{p₀}`. All representations are of `G(𝔸_f)` over a field `R` of characteristic
zero, and the coefficients `c` lie in a field `K₀` with an algebra map to `R`.

* `heckeLocalOperator hsplit ρ s c f` (definition): the endomorphism `h ∘ f` of the
  `K_c`-fixed vectors of `ρ`. This is `splitLocalHeckeAction ρ hsplit f` followed by the action
  of `levelHeckeCombination K_c R s c`.
* `fixedVectorsMap_splitLocalHeckeAction` and `fixedVectorsMap_heckeLocalOperator`: an
  intertwining map `φ : ρ → σ` commutes, on fixed vectors, with the local spherical Hecke
  operator and with `h ∘ f`.
* `trace_heckeLocalOperator_of_equiv hsplit s c f e`: if `e` is an equivalence of
  representations from `ρ` to `σ`, then `h ∘ f` has the same trace on the fixed vectors of `σ`
  as on those of `ρ`. The proof conjugates by the induced equivalence of fixed vectors
  (`fixedVectorsEquiv`).
* `trace_eq_zero_of_not_finite`: over a field, an endomorphism of a module that is not finitely
  generated has trace zero (by Mathlib's definition of `LinearMap.trace`).
* `trace_baseChange_of_field`: for a field extension `L / k` and an endomorphism `T` of a
  `k`-module `M`, the trace of `L ⊗ T` is the image of the trace of `T`. No finiteness is
  assumed: when `M` is not finitely generated, neither is `L ⊗ M`, and both traces vanish.
* `rationalHeckeCoefficients_coe` and `sum_mapRange_tmul`: two computational lemmas. The
  coefficients of a rational Hecke function over `R'` are the images of its rational
  coefficients. A rational combination of vectors `a ⊗ E q` equals `a` tensored with the same
  combination of the vectors `E q`.
* `trace_heckeLocalOperator_directSum_copies hsplit s c f σ`: for a finite type `I` and a family
  of representations `σ_z`, the trace of `h ∘ f` on the fixed vectors of
  `⨁_{(i, z) ∈ I × Z} σ_z` is `|I|` times its trace on the fixed vectors of `⨁_z σ_z`. When the
  fixed vectors of `⨁_z σ_z` form a finitely generated module, the proof writes `h ∘ f` on the
  copies as `∑_i inc_i ∘ (h ∘ f) ∘ pr_i` and uses `tr(AB) = tr(BA)`. Here `inc_i` and `pr_i`
  are induced on fixed vectors by `copyInclusion` and `copyProjection`. Otherwise both traces
  are zero: for nonempty `I`, the fixed vectors of the copies are not finitely generated either,
  since `pr_i` maps them onto those of `⨁_z σ_z`; for empty `I`, the operator on the copies is
  an empty sum.
* `quotientDirectSumHeckeLocalOperator hsplit s c f σ` (definition): the operator `h ∘ f` on
  `quotientDirectSumFixedVectors σ K_c`, the fixed vectors of a direct sum of representations
  `σ_z` on quotient modules `M_z ⧸ p_z`, with the additive group structure
  `quotientDirectSumAddCommGroup`.
* `trace_heckeLocalOperator_of_equiv_quotientDirectSum_copies hsplit s c f σ e`: for a finite
  type `I`, if `ρ` is equivalent to `⨁_{(i, z) ∈ I × Z} σ_z` with each `σ_z` on a quotient
  module, the trace of `h ∘ f` on the fixed vectors of `ρ` is `Nat.card I` (cast to `R`) times
  its trace on `quotientDirectSumFixedVectors σ K_c`.

For a field extension `L / k` with compatible algebra maps from `K₀`, and a smooth
representation `π` of `G(𝔸_f)` over `k`, the fixed vectors of the scalar extension
`baseChangeRepresentation L π` are identified with `L ⊗_k` (the fixed vectors of `π`) by
`fixedVectorsBaseChangeEquiv`:

* `splitLocalHeckeAction_baseChange`, `levelHeckeCombination_smul_baseChange` and
  `heckeLocalOperator_baseChange`: this identification carries the scalar extension of the local
  spherical Hecke operator, of the action of `h`, and of `h ∘ f` over `k` to the corresponding
  operator over `L`.
* `trace_heckeLocalOperator_baseChange hsplit s c f π hπ`: the trace over `L` of `h ∘ f` on the
  fixed vectors of `baseChangeRepresentation L π` is the image in `L` of its trace over `k` on
  the fixed vectors of `π`.

## The trace on the Harris CM tower

In this section `D` is central simple unitary data with an algebra `A` of degree `r + 1`
and dimension `(r + 1)²` over a CM field `F` with totally real subfield `E`. Here `C` is a set
of Harris signature charts, `q` is the representability
statement of the tower, `ρ` is an algebraic representation of the group over a number field `K`
on `W`, `U` is a small level, and `hsplit` states that the level `K_U` of `U` splits at `p₀` as
`L_p × K^{p₀}`. The Betti tower over `K` is the tower `colim_U H^i(S_U(ℂ)^I, W)` of
`cmHarrisBettiComponentLevelCohomology D C ρ I i`, and the complex Betti tower is the tower of
`cmHarrisComplexBettiLevelCohomology D C ρ I i`.

* `cmHarrisTowerFixedHeckeLocalTrace_eq_algebraMap … u hdiv hnat ℓ lam i`: let `u` be a
  complex uniformization (`CMHarrisComplexUniformization`) with index type `I = u.index`. Assume
  that `D` is a division algebra and that the `λ`-adic–Betti comparison
  `CMHarrisLambdaBettiNaturalityStatement` holds (`hnat`). Then `tr(h ∘ f | N^i_λ)` is the
  image in `K_λ` of the trace of `h ∘ f` on the `K_U`-fixed vectors of the Betti tower over `K`
  of `I` copies. The proof identifies the `λ`-adic tower with its scalar extension to `K_λ` by
  `TensorProduct.lid`. The comparison of `hnat` then identifies that scalar extension with the
  scalar extension of the Betti tower (`towerRepresentationBaseChangeEquivOfIso`), after which
  `trace_heckeLocalOperator_baseChange` applies.
* `trace_heckeLocalOperator_complexBetti … I i`: for an embedding `K → ℂ`, the trace of
  `h ∘ f` on the `K_U`-fixed vectors of the complex Betti tower is the image in `ℂ` of its
  trace on the Betti tower over `K`. The complex Betti tower is the scalar extension of the
  Betti tower over `K`.
* `trace_heckeLocalOperator_complexBetti_eq_card_mul … hdiv hMat I i` (**Matsushima's formula
  for traces**): if `D` is a division algebra and Matsushima's formula
  `CMHarrisBettiTowerMatsushimaStatement D C ρ` holds (`hMat`), then for every finite `I` the
  trace of `h ∘ f` on the `K_U`-fixed vectors of the complex Betti tower is `|I|` times the trace
  of `quotientDirectSumHeckeLocalOperator` on the `K_U`-fixed vectors of
  `⨁_χ H^i(𝔤_ℂ, K∞; 𝒜_χ ⊗ W_{χ⁻¹})`, where `χ` runs over the characters of the positive real
  scalars and the summands are `D.automorphicCharacterCohomologyAction`.
* `cmHarrisTowerFixedHeckeLocalTrace_eq_card_mul … u hdiv hnat hMat ℓ lam ι hι i` (**the trace
  form of Matsushima's formula on the Harris CM tower**): under the hypotheses of the two
  previous results, for every ring homomorphism `ι : K_λ → ℂ` whose restriction to `K` is the
  chosen embedding `K → ℂ`,

  `ι(tr(h ∘ f | N^i_λ)) = |u.index| · tr(h ∘ f | (⨁_χ H^i(𝔤_ℂ, K∞; 𝒜_χ ⊗ W_{χ⁻¹}))^{K_U})`.

The trace factor is the cardinality `|u.index|` of the supplied finite index type. For the
classical count `|ker¹(ℚ, G)|`, see Harris–Taylor, *The Geometry and Cohomology of Some Simple
Shimura Varieties*, III.1–2, printed pp. 92 and 103, and Kottwitz, *Points on some Shimura
varieties over finite fields*, §8, printed p. 400.
