# Chamber and norm-one Siegel decay of full-group square-integrable forms

The module proves two theorems without further hypotheses:
`topSquareIntegrableChamberDecay`, of type `TopSquareIntegrableChamberDecayStatement`,
and `topSquareIntegrableNormOneSiegelDecay`, of type
`TopSquareIntegrableNormOneSiegelDecayStatement`. It also defines the
proposition `ProperEisensteinPairingRegularityFromContinuationStatement`,

`EisensteinMeromorphicContinuationStatement.{0} →
EisensteinUnitaryExponentStatement → ProperEisensteinPairingRegularityStatement`,

and proves it as `properEisensteinPairingRegularity_of_continuation`. This
removes the test-decay hypothesis from an existing reduction.

## Hypotheses of the two decay statements

Both decay statements have the same hypotheses:

- `F` is a number field.
- `G` is an affine group scheme over `Spec F`, locally of finite type, with
  affine structure morphism.
- `fam` is a standard parabolic family of `G`. The family contains the
  connected reductivity of `G`, the maximal split torus `fam.T` with embedding
  `fam.i` and generic cocharacter `fam.ν`, and the minimal and full standard
  parabolics `fam.bot` and `fam.top`.
- `K ⊆ G(𝔸)` is a maximal compact subgroup (`IsMaximalCompactSubgroup`) with
  Iwasawa coverage `P₀(𝔸) K = G(𝔸)` for the minimal standard parabolic
  `P₀ = fam.p fam.bot` (`IsIwasawaCompact`).
- `rho : G → GL_N` is a closed matrix embedding (`IsClosedSubgroup rho`) with
  `0 < N`.
- `hsmooth` and `hcalc` are the smooth structure of relative dimension `d` and
  the adelic differential commutator that define derivatives.
- `ψ : G(𝔸) → ℂ` is a square-integrable inducing form for `K` along the full
  parabolic `fam.p fam.top` (`IsSquareIntegrableInducedForm`). For the full
  parabolic, `ψ` is a square-integrable automorphic form on `G(𝔸)`.

## Conclusions

`TopSquareIntegrableChamberDecayStatement` concludes, for every algebraic Siegel
setup `(T₀, j)` of `G` on `(fam.T, fam.i, fam.ν)` (`IsSiegelAlgebraicSetup`),
`fam.HasSiegelLogDecayAlongLevi j rho fam.top ψ`. Spelled out, for every chamber
threshold `t`, compact set `Ω ⊆ G(𝔸)`, bound `B ≥ 0` and `p : ℕ` there is
`C ≥ 0` with

`‖ψ(a x)‖ σ(a)^p ≤ C δ₀(a)^{1/2}`

for every `a` in the weak simple-root chamber of threshold `t` and every
`x ∈ Ω`. Here `a` is the torus point viewed in `G(𝔸)`, `σ(a) = 1 + log‖a‖`
with `‖a‖` the adelic height defined by `rho`, and `δ₀` is the Siegel
modulus. The condition that the simple-root logarithms outside `fam.top` are at most
`B` is empty, because `fam.top` contains every simple root.

`TopSquareIntegrableNormOneSiegelDecayStatement` concludes
`HasNormOneSiegelRapidDecay rho ψ`. For every algebraic Siegel setup of `G`,
with any maximal split torus and cocharacter, every compact factor data `C`,
threshold `t`, compact `Ω` and `n : ℕ`, there is `B ≥ 0` with

`‖ψ(x)‖ σ(x)^n ≤ B δ₀(a)^{1/2}`

for every Siegel point `x` with torus coordinate `a` that lies in the
norm-one subgroup `G(𝔸)¹`. Here `σ(x) = 1 + log max(1, ‖x‖)` is
`adelicLogHeight` for the source norm defined by `rho`.

## Proof

`topSquareIntegrableChamberDecay` is the case `J = fam.top` of
`squareIntegrableInducedFormAmbientDecay`, which proves
`SquareIntegrableInducedFormAmbientDecayStatement`. That statement holds for
every standard index `J`. Its connected-reductivity premise is
`fam.connectedReductive`. Its other premises are the hypotheses above.

`topSquareIntegrableNormOneSiegelDecay` applies the reduction
`topSquareIntegrableNormOneDecayReduction`, of type
`TopSquareIntegrableChamberDecayStatement →
TopSquareIntegrableNormOneSiegelDecayStatement`, to the first theorem. The
reduction moves the test to the standard family of the given Siegel setup.
There it writes each norm-one Siegel point as its torus coordinate times a
point of a fixed compact set and compares logarithmic heights.

`properEisensteinPairingRegularity_of_continuation` applies
`properEisensteinPairingRegularityReduction`, of type
`EisensteinMeromorphicContinuationStatement.{0} →
EisensteinUnitaryExponentStatement →
TopSquareIntegrableNormOneSiegelDecayStatement →
ProperEisensteinPairingRegularityStatement`, to the second theorem. The
two remaining premises are the hypotheses of
`ProperEisensteinPairingRegularityFromContinuationStatement`.
`EisensteinMeromorphicContinuationStatement` gives the meromorphic
continuation of Eisenstein series with values in a Fréchet space of functions
of uniform moderate growth. `EisensteinUnitaryExponentStatement` gives
subunitary shift equations for the constant terms of Eisenstein series at
unitary parameters. Its sources are E. Lapid, *On Arthur's asymptotic inner
product formula of truncated Eisenstein series*, Clay Math. Proc. 13 (2011),
309–331, Proposition 4, (13) and Lemma 6, and Delorme (2023), (4.2)–(4.4),
pp. 16–17.

## Relation to the sources

Delorme, *On the spectral theorem of Langlands*, Adv. Math. 426 (2023)
109107, §3.4 (p. 15), states that square-integrable automorphic forms lie in
the Schwartz space `𝒞(G)`. It cites Lemmas I.4.1 and I.4.11 of
Mœglin–Waldspurger, *Spectral Decomposition and Eisenstein Series* (1995),
pp. 49 and 74–77. The two theorems here give the pointwise Siegel-set form
of that rapid decay for one square-integrable form, without derivatives.
They do not state the inclusion in `𝒞(G)`. Delorme's (4.6) (p. 17, proof
continuing on p. 18) says that for a proper parabolic `P ≠ G` the Eisenstein
series `E_P(·, φ, λ)` with `φ ∈ 𝒜²_P(G)` and imaginary `λ` lies in
`𝒜^{temp,c}(G)`: its pairing polynomial with every `ψ ∈ 𝒜²(G)` vanishes. The
proof studies the integral `I(λ)` over `[G]¹` of the Eisenstein series times
the conjugate of `ψ`, which converges by (3.7) because `ψ` lies in `𝒞(G)`. In the Library this is the
order-zero test input of `properEisensteinPairingRegularityReduction`. The
companion page `AdelicSquareIntegrableInducedSiegelDecayProof.md` describes
how the ambient estimate is derived and how its argument relates to I.4.11.
