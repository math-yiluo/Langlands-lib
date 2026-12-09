# Kottwitz's spectral isolation from the Hecke model and the Euler characteristic

The module `Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzSpectralIsolationReduction`
(namespace `Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame`) derives Kottwitz's
spectral isolation on the Harris CM tower,
`CMHarrisKottwitzSpectralIsolationStatement` (module
`Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzHeckeTraceReduction`), from two
propositions taken as hypotheses:

- `CMHarrisTowerSemisimpleHeckeModelStatement` (module
  `Langlands.Shimura.PEL.HarrisTaylorCMKottwitzHeckeModel`): when every nonzero element of `A`
  is a unit, there are finite-dimensional semisimple modules `B i` over the Hecke algebra over
  `K` of the ordinary level `K_U` of `U`, with Hecke-compatible isomorphisms
  `K_λ ⊗_K B i ≃ H^i(S, W)_λ^{K_U}` for every coefficient place `λ` and degree `i`;
- `CMHarrisKottwitzEulerCharacteristicStatement` (module
  `Langlands.Shimura.PEL.HarrisTaylorCMKottwitzEulerCharacteristic`): under the hypotheses of
  the spectral-isolation statement there is an integer `a` with
  `∑_{i ≤ 2(n - 1)} (-1)^i dim_{K_λ} W^i(π_f)_λ = n · a` for every `λ`, where
  `W^i(π_f)_λ = Hom_{H(K_U)}((π_f ⊗_K K_λ)^{K_U}, N^i_λ)` is
  `cmHarrisLambdaTowerHeckeMultiplicity` and `N^i_λ` is the `K_U`-fixed part of
  `H^i(S, W)_λ ⊗_{K_λ} K_λ`.

This file does not prove these two propositions; its theorems take them as hypotheses.

## Main statements

Fix the data of the Harris CM tower (`D`, `C`, the geometric inputs, `q`, `ρ`, `existence`,
`geometry`, `hRigid`) and a level `U`. Write `h = ∑_{g ∈ s} c(g) [K_U g K_U]` over `K`
(`levelHeckeCombination`), and for a prime `p₀` with `K_U = L_p × K^{p₀}` (hypothesis `hsplit`)
and a spherical function `f ∈ LevelHeckeAlgebra ℚ L_p`, write
`tr(h_λ ∘ f | N^i_λ)` for `cmHarrisTowerFixedHeckeLocalTrace … i s c hsplit f`.

**`cmHarrisTowerFixedHeckeLocalTrace_eq_trace`.** `tr(h_λ ∘ f | N^i_λ)` is the trace on `N^i_λ`
of the image over `K_λ` of the single Hecke element `h · f_glob`, where
`f_glob = KottwitzUnramified.globalizeRational hsplit K f` is `f` as an element of the Hecke
algebra of `K_U` over `K`.

**`cmHarrisTowerFixedHeckeLocalTrace_eq_mul_finrank` (the trace in one degree).** Assume every
nonzero element of `A` is a unit and `CMHarrisTowerSemisimpleHeckeModelStatement` at `U`. Let
`π_f` be an admissible representation of `G(𝔸_f)` over `K`, irreducible over `K̄`, with a nonzero
`K_U`-fixed vector, and let `(s, c, S₁)` be an isolating Hecke datum for `π_f`
(`IsCMHarrisKottwitzIsolatingHeckeDatum`). Let `p₀` be a prime unramified in `F`, `c'` an
unramified chart at `p₀` whose level `L_p` gives `K_U = L_p × K^{p₀}`, and
`e : π_f ≅ π_{p₀} ⊠ π^{p₀}` a factorization. Then for every spherical function `f` with rational
values, every coefficient place `λ` and every degree `i`,

`tr(h_λ ∘ f | N^i_λ) = tr(f | π_{p₀}^{L_p}) · dim_{K_λ} W^i(π_f)_λ`,

where `tr(f | π_{p₀}^{L_p})` is `KottwitzLocal.sphericalHeckeTrace π_{p₀} f`, mapped to `K_λ`.

**`cmHarrisKottwitzSpectralIsolation_of_inputs` (the reduction).**

`CMHarrisTowerSemisimpleHeckeModelStatement … U →
CMHarrisKottwitzEulerCharacteristicStatement … U →
CMHarrisKottwitzSpectralIsolationStatement … U`,

at the universe parameters `wS` and `wR` of the three statements. The integer of the
conclusion is the integer `a` of the Euler characteristic statement and the exceptional set of
primes is empty.

## Origin

R. Kottwitz, *On the λ-adic representations associated to some simple Shimura varieties*,
Invent. Math. 108 (1992). In §1 (printed p. 655) Kottwitz chooses a function `f^∞` in the
Hecke algebra of level `K` that acts by `0` on every irreducible constituent of the
cohomology `H^i(S_K(ℂ), 𝓕)` (for all `i`) other than those isomorphic to `π_f^K`, normalized
by `tr π_f(f^∞) = 1`. For a prime `p` outside a finite set, conditions (a)–(c) (printed
pp. 655–656) say that `G` is unramified at `p`, that `K = K^p K_p` with `K_p` hyperspecial, and
that `f^∞` is the product of a function `f^p` away from `p` and the unit element of the Hecke
algebra of `K_p`. Section 5 recalls these choices (printed p. 661). It evaluates the trace of
`Φ^j` on the virtual representation `W(π_f)_λ` as the spectral expression (5.4)
`∑_{π_f'} tr π_f'(f^p f_p) a(π_f')` (printed p. 663). Since `f_p` is bi-invariant under `K_p`,
`tr π_f'(f^p f_p) = tr π'^p(f^p) tr π'_p(f_p)`. By the choice of `f^p` and the second assertion
of Lemma 4.2, only the summand of `π_f` survives, and this gives (5.5).

The coefficient `a(π_f)` (printed p. 657) is defined from the multiplicities `m(π_f ⊗ π_∞)` and
the traces `tr π_∞(f_∞)`. With Matsushima's formula (printed p. 655; Borel–Wallach, *Continuous
cohomology*, 2nd ed., VII.5.2), Lemma 3.2 (printed p. 659) and Lemma 4.2 (printed p. 660),
`∑_i (-1)^i dim W^i(π_f) = N_∞ · a(π_f)`, where `W^i(π_f) = Hom_{H(K)}(π_f^K, H^i(S_K(ℂ), 𝓕))`
is the Hecke Hom multiplicity space of the canonical model. So `a(π_f)` is this alternating
Euler characteristic divided by `N_∞`. (The function `h` chosen in the proof of Lemma 4.2,
printed p. 661, is a different isolating function: it isolates `π_f` among the finite parts
with nonzero `K`-fixed vectors whose archimedean partners lie in `Π_∞`, and serves to compare
the two archimedean test functions `f_∞` and `f̄_∞` in the trace formula.)

On the Harris CM tower the complex points of the PEL moduli space are the disjoint union of
`|ker¹(ℚ, G)|` copies of `S_K(ℂ)`. Under the signature hypothesis of the statements,
`N_∞ = n`. The alternating sum of the dimensions of the multiplicity spaces
`W^i(π_f)_λ = Hom_{H(K_U)}((π_f ⊗_K K_λ)^{K_U}, N^i_λ)` is therefore `n · a` with
`a = |ker¹(ℚ, G)| · a(π_f)`. This is the content of `CMHarrisKottwitzEulerCharacteristicStatement`,
whose Markdown gives the computation. The Lean proof follows the route of §5 degree by degree on
the fixed vectors of the `λ`-adic tower. The semisimple Hecke model plays the role of
Matsushima's formula. The isolating datum `(s, c, S₁)` (`IsCMHarrisKottwitzIsolatingHeckeDatum`)
plays the role of `f^∞ = f^p · 1_{K_p}`. The Euler
characteristic statement supplies the coefficient `n · a`.

## The Lean proof

**One Hecke element.** `cmHarrisTowerFixedHeckeLocalTrace_eq_trace` unfolds the definition of
the local trace, which composes the action of the image of `h` over `K_λ` with
`splitLocalHeckeAction f`. The image of `h` over `K_λ` is the image under
`changeCoefficientRing` of `h` over `K` (`changeCoefficientRing_levelHeckeCombination`), and
`splitLocalHeckeAction f` is the action of `globalizeRational hsplit K_λ f`, which is the image of
`globalizeRational hsplit K f` (`KottwitzUnramified.globalizeRational_smul`,
`KottwitzUnramified.changeCoefficientRing_globalizeRational`). The composite is the action of
the image of the product.

**The trace in one degree.** From the Hecke model take `B i`, finite dimensional and
semisimple, and the isomorphism `K_λ ⊗_K B i ≃ H^i(S, W)_λ^{K_U}`; the Library's
`heckeModelExtendScalars` turns it into a Hecke-compatible isomorphism
`K_λ ⊗_K B i ≃ N^i_λ` onto the fixed vectors of the scalar extension. Then:

- `f_glob` acts on `π_f^{K_U}` as the scalar `tr(f | π_{p₀}^{L_p})`: by
  `globalizeRational_smul` it acts as `splitLocalHeckeAction f`, and
  `KottwitzUnramified.splitLocalHeckeAction_eq_smul` applies over the algebraic closure of `K`,
  with the commutativity of the Hecke algebra of the chart level
  (`KottwitzUnramified.unramifiedChartHeckeCommutative`).
- The image of `h` over `K_λ` kills every simple Hecke submodule of `N^i_λ` not isomorphic to
  `(π_f ⊗_K K_λ)^{K_U}`: the representation of `G(𝔸_f)` on `H^i(S, W)_λ ⊗_{K_λ} K_λ` is admissible
  (the Library's `cmHarrisLambdaTowerAdmissibleContinuous` together with
  `HeckeFactorization.isAdmissible_extendScalars`), so
  `LevelHecke.smul_eq_zero_of_isolating` applies, with the isolation clause of the datum taken
  at `M = K_λ`.
- `tr(h | π_f^{K_U}) = 1` is the trace clause of the datum.

`LevelHecke.trace_changeCoefficientRing_mul_eq_mul_finrank`, applied with `x = h`,
`y = f_glob` and `c = tr(f | π_{p₀}^{L_p})`, gives
`tr(h_λ ∘ f | N^i_λ) = c · dim_{K_λ} Hom_{H(K_U)}((π_f ⊗_K K_λ)^{K_U}, N^i_λ)`, and this Hom space is
`W^i(π_f)_λ`.

**The reduction.** Given the hypotheses of the target, the Euler characteristic statement gives
the integer `a`; take the exceptional set `S = ∅` (the clause of the datum on `S₁` is not used).
For `p₀`, `c'`, the factorization and `f`, the trace in one degree gives
`tr(h_λ ∘ f | N^i_λ) = χ · d_i` with `χ = tr(f | π_{p₀}^{L_p})` and `d_i = dim W^i(π_f)_λ`, and
`∑_i (-1)^i d_i = n · a`. The private lemma `sum_alternating_mul_eq` then gives
`∑_i (-1)^i tr(h_λ ∘ f | N^i_λ) = n · (a · χ)` in `K_λ`, which is the conclusion of the target
statement.
