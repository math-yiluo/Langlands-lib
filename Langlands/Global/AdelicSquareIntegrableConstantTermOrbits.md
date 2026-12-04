# Constant terms of square-integrable inducing forms: orbits under the split component

Module `Langlands.Global.AdelicSquareIntegrableConstantTermOrbits`, namespace
`Langlands.Global.StandardParabolicFamily`. The statements are internal.

## Setting and source

Let `fam` be a standard parabolic family of a connected reductive group `G` over a number field
`F`, with maximal split torus `T`, and let `Q ⊊ I` be standard indices (`Δ_0^Q ⊊ Δ_0^I`). Let
`φ ∈ 𝒜²_I` be a square-integrable inducing form in the sense of Lapid, *On Arthur's asymptotic
inner product formula of truncated Eisenstein series* (2011), §2, p.311
(`IsSquareIntegrableInducedForm`).

Lapid normalizes exponents by the half modulus (§2, (1), p.311): the summands of the expansion
(1) of a form on `U_Q(𝔸) M_Q(F) \ G(𝔸)` are `e^{⟨μ, H_Q(g)⟩} p(H_Q(g)) ψ(g)` with
`ψ(ag) = δ_Q(a)^{1/2} ψ(g)` for `a ∈ A_Q`. So an exponent `λ` of the ordinary action of `A_Q` is
`λ = μ + ρ_Q` with the normalized exponent `μ`. For a form in `𝒜²_I`, the real part of every
normalized exponent `μ` of a constant term is a combination of simple roots with strictly
negative coefficients. This is the necessity direction of the square-integrability criterion of
Mœglin–Waldspurger, *Spectral decomposition and Eisenstein series* (1995), I.4.11, p.74 (proof
pp.74–77), stated there for forms with a unitary central character that are square-integrable
modulo the centre (I.2.5, p.26), as Lapid applies it to the forms of `A²_P` in the proof of
Lemma 6 (§6, p.322). The signs concern `μ`, not `λ`: the constant function on
`SL_2(F) \ SL_2(𝔸)` has ordinary exponent `0` along the Borel subgroup and normalized exponent
`−ρ = −α/2`. The module puts this fact in the form used for the convergence near `ω = 0` of the
twisted Levi integrals of truncated square-integrable forms (Lapid 2011, §5.2, p.320): a
decomposition of the constant term `φ_Q` into functions with polynomial orbits under the positive
split component `A_Q`, together with a formula for the absolute values of their exponents on
`A_Q`.

## Results

* `norm_parameterPower_eq_exp_pair`. Let `x` be a point of `P_J(𝔸)` with the same image in `G(𝔸)`
  as a point `t` of `T(𝔸)` whose logarithm (`characterLog`) is the functional of a real cocharacter
  `v ∈ 𝔞_0` (`PositiveRealTorus.cocharacterFunctional`). Then for every parameter
  `μ ∈ 𝔞_{J,ℂ}^*`

  `|x^μ| = e^{⟨Re μ, v⟩}`,

  where `Re μ` is restricted to `T` (`chamberEmbedding`) and paired with `v`
  (`RealTorusSpace.pair`). Proof: `x` is the image of `t` in `P_J(𝔸)` because `P_J(𝔸) → G(𝔸)` is
  injective; `|x^μ| = e^{Re ⟨μ, H_J(x)⟩}`, and the logarithm of `x` is the restriction of the
  logarithm of `t`.

* `exists_pair_chamberEmbedding_eq_sum`. Let the normalized parameter `μ` of `P_Q` have strictly
  negative relative simple-root coefficients in `M_I`
  (`HasNegativeRelativeExponentCoefficients I Q μ`: the restrictions to the split component `A_Q`
  of `Re μ` and of `∑_α d_α α`, `α ∈ Δ_0^I ∖ Δ_0^Q`, `d_α < 0`, agree). Then there is a function
  `d` on the character lattice with all values negative such that, for every finite set `S` of
  characters with `S = Δ_0^I ∖ Δ_0^Q` and every `v ∈ 𝔞_Q` (`rootAnnihilator`),

  `⟨Re μ, v⟩ = ∑_{α ∈ S} d_α ⟨α, v⟩`.

  Proof: `Re μ − ∑_α d_α α` restricts to zero on `A_Q`, hence lies in the real span of `Δ_0^Q`
  (`ker_restrictReal_splitComponent`), and the roots of `Δ_0^Q` vanish on `𝔞_Q`.

* `hasNegativeRelativeExponentCoefficients_of_squareIntegrable`. Let `K` be a maximal compact
  subgroup of `G(𝔸)` with `P_∅(𝔸) K = G(𝔸)`, `φ ∈ 𝒜²_I`, `Q ⊊ I`, and let `φ_Q = ∑_{μ ∈ s} c_μ` be
  a decomposition into automorphic forms with normalized exponents `μ`
  (`IsAutomorphicExponentDecomposition`). Then every `μ ∈ s` with `c_μ ≠ 0` has strictly negative
  relative simple-root coefficients in `M_I`.

  This is the statement of `squareIntegrableConstantTermExponentSigns`
  (`SquareIntegrableConstantTermExponentSignsStatement`) without its hypothesis that the groups
  `K ∩ M_J(𝔸)` are maximal compact, which the proof of that theorem does not use. The proof is the
  same: when the matrix embedding has rank `0` the group `G(𝔸)` is trivial and the statement is
  vacuous; otherwise the decay of `φ` on Siegel sets along the Levi
  (`squareIntegrableInducedFormAmbientDecay`) gives the signs
  (`inducingConstantTermStrictSigns`).

* `exists_polynomialOrbits_constantTerm_of_squareIntegrable`. Under the same hypotheses on `K`,
  for `φ ∈ 𝒜²_I` and `Q ⊊ I` there are natural numbers `k`, `n`, parameters `λ_1, …, λ_k` of
  `P_Q`, functions `f_1, …, f_k` on `G(𝔸)` and functions `d_1, …, d_k` on the character lattice
  with all values negative such that

  1. each `f_j` has polynomial orbits of degree at most `n` with exponent `λ_j` under `A_Q`
     (`HasPolynomialOrbit`): `f_j(a g) = a^{λ_j} p_{j,g}(H_Q(a))` for `a ∈ A_Q`;
  2. `φ_Q = ∑_j f_j`;
  3. for every finite set `S` of characters with `S = Δ_0^I ∖ Δ_0^Q` and every point `x` of
     `P_Q(𝔸)` with the same image in `G(𝔸)` as a point of `T(𝔸)` whose logarithm is the functional
     of some `v ∈ 𝔞_Q`,

     `|x^{λ_j}| = |x^{ρ_Q}| · e^{∑_{α ∈ S} d_{j,α} ⟨α, v⟩}`.

  Proof. The constant term `φ_Q` is automorphic on `U_Q(𝔸) M_Q(F) \ G(𝔸)`
  (`constantTermAutomorphy`), so it has a decomposition `φ_Q = ∑_{μ ∈ s} c_μ` with normalized
  exponents (`adelicNormalizedExponentDecompositionReduction` applied to
  `parabolicHarishChandraFiniteness`). The `f_j` are the nonzero components `c_μ`, enumerated, and
  `λ_j = μ_j + ρ_Q` is the corresponding exponent for the unnormalized action (`hasExponent_iff`);
  `n` is the largest of the degrees. Property 3 is `norm_parameterPower_eq_exp_pair` for `μ_j`
  and `ρ_Q`, with `exists_pair_chamberEmbedding_eq_sum` for the signs of
  `hasNegativeRelativeExponentCoefficients_of_squareIntegrable`.
