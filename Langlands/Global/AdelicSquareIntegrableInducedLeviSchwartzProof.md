# The weighted Schwartz estimate for `A^2_P` on the Levi quotient

Module `Langlands.Global.AdelicSquareIntegrableInducedLeviSchwartzProof`, namespace
`Langlands.Global`.

The module proves

```
theorem squareIntegrableInducedFormLeviSchwartz :
    SquareIntegrableInducedFormLeviSchwartzStatement
```

The statement is in `Langlands.Global.AdelicWeakConstantTermLeviEstimates`, and this module does
not change it. The theorem is unconditional and uses only the axioms `propext`,
`Classical.choice` and `Quot.sound`.

## The statement

Let `F` be a number field, `G` a connected reductive group over `F`, `K ⊆ G(𝔸)` a maximal
compact subgroup, `rho` a closed matrix embedding of `G`, and `𝓕` a compatible family of
standard parabolic subgroups whose minimal member satisfies `P_∅(𝔸) K = G(𝔸)`
(`IsIwasawaCompact (𝓕.p 𝓕.bot) K`). Let `J` be a standard index, `P = P_J` with Levi subgroup
`M = M_J`, and let `φ` be in `A^2_P` for `K` (`IsSquareIntegrableInducedForm`). Write
`ι = map F M G (𝓕.l J ≫ 𝓕.p J)` for the inclusion `M(𝔸) → G(𝔸)` and `σ_{[M]}` for
`rationalLogHeight` of `M` for `rho` restricted along `M → P → G`. Then for every `n : ℕ` the
function

`(k, m) ↦ φ(ι(m) k) σ_{[M]}(m)^n`

on `K × M(F) \ M(𝔸)^1`, with `m` the chosen representative `Quotient.out` of its class, is in
`L²` (`MemLp _ 2`) for the pairing measure `𝓕.squareIntegrablePairingMeasure K hK.isCompact J`,
which is the product of the Haar probability measure of `K` and the invariant measure of
`M(F) \ M(𝔸)^1`.

No hypothesis is added: `K` is any maximal compact subgroup with `P_∅(𝔸) K = G(𝔸)`, not
necessarily in good position, and `A^2_P` and the pairing measure are those of that `K`.

## Proof

The proof is one application:

```
squareIntegrableInducedFormLeviSchwartz_of_siegelDecay squareIntegrableInducedFormSiegelDecay
```

1. `squareIntegrableInducedFormSiegelDecay` (module
   `Langlands.Global.AdelicSquareIntegrableInducedSiegelDecayProof`) proves
   `SquareIntegrableInducedFormSiegelDecayStatement`: under the same hypotheses on `F`, `G`, `K`,
   `rho`, `𝓕`, `J` and `φ`, for every algebraic Siegel setup of `M`, compact factors `C`,
   threshold `t`, compact `Ω ⊆ M(𝔸)` and `n : ℕ` there is `B` with

   `‖φ(ι(x) k)‖ ≤ B · siegelModulus(a)^{1/2} / σ_M(x)^n`

   for every norm-one point `x` of the Siegel set of `M` with torus coordinate `a` and every
   `k ∈ K`, where `σ_M = adelicLogHeight` of `M` for the restricted embedding. Its proof
   obtains ambient Siegel chamber decay from compact local square bounds, the vanishing of the
   weak constant terms along the relative maximal parabolics `P_{J ∖ α}`, `α ∈ J`, and a
   one-root bound for the remainder after the ordinary constant term, and then restricts to the
   norm-one Levi and transports the bound to an arbitrary Siegel setup of `M`. Its Markdown
   page describes this.
2. `squareIntegrableInducedFormLeviSchwartz_of_siegelDecay` (module
   `Langlands.Global.AdelicSquareIntegrableInducedSiegelDecayReduction`) derives the weighted
   `L²` statement from that pointwise bound. It takes the Siegel data of `M` and the exponent
   `e` supplied by `normOneSiegelDecayIntegrability` (module
   `Langlands.Global.AdelicNormOneSiegelDominatedIntegrability`), for which every measurable
   left `M(F)`-invariant function `M(𝔸) → [0, ∞]` bounded by `siegelModulus(a) / σ_M(x)^e` at
   the norm-one points of the Siegel set has finite integral over `M(F) \ M(𝔸)^1`, applies
   the decay bound with exponent `n + e` and constant `B`, uses `1 ≤ σ_{[M]}(x) ≤ σ_M(x)` to
   bound `(‖φ(ι(x) k)‖ σ_{[M]}(x)^n)² / (B² + 1)` by `siegelModulus(a) / σ_M(x)^e`, integrates
   over the probability space `K`, and concludes by Tonelli on `K × M(F) \ M(𝔸)^1`. The left
   `M(F)`-invariance of `φ ∘ ι` and of `σ_{[M]}` makes the integrand independent of the
   chosen representatives.

## Relation to the sources

P. Delorme, *On the spectral theorem of Langlands*, Adv. Math. 426 (2023) 109107, §3.4, p. 15,
states the inclusion `𝒜^2(G) ⊂ 𝒞(G)` of square-integrable automorphic forms in the Schwartz
space `𝒞([G])` (p. 9), "from [MW], Lemmas I.4.1 and I.4.11", where [MW] is C. Mœglin and
J.-L. Waldspurger, *Spectral Decomposition and Eisenstein Series* (1995): I.4.1, p. 49, bounds
an automorphic form on a Siegel set by its cuspidal data, and I.4.11, pp. 74–77, characterizes
square-integrable automorphic forms with unitary central character by the strict negativity of
the real parts of their cuspidal exponents. Delorme uses the inclusion, with (2.10) (p. 8) and
Proposition 3.5, for the absolute convergence of the pairing (3.7) with the weak constant term.

The theorem here is the form of that inclusion used for the pairing: it is applied to the Levi
subgroup `M` and to the slices `m ↦ φ(m k)`, `k ∈ K`, of a form in `A^2_P`, restricted to
`M(𝔸)^1`, where they agree with the normalized slices `m ↦ δ_P(m)^{-1/2} φ(m k)` of
Mœglin–Waldspurger I.2.17, pp. 37–38. It keeps only the consequence of the Schwartz estimates
that the pairing needs, namely the square integrability of `φ σ_{[M]}^n` for every `n` on
`K × M(F) \ M(𝔸)^1`; it does not state membership in a Schwartz space, and it involves no
derivative of `φ`.

The implemented route differs from the sources. The pointwise input
`squareIntegrableInducedFormSiegelDecay` is a derived argument through the ordinary constant
terms along relative maximal parabolics; it does not formalize I.4.1 or I.4.11 as stated. The
passage from the pointwise Siegel-set bound to weighted square integrability follows Delorme's
description of `𝒞([G])` on Siegel domains ((2.3), p. 7; (2.7)–(2.8) and Lemma 2.1, p. 8) and
the integrability of `Ξ² σ^{-e}` on the quotient, which the Library has as
`siegelDominatedIntegrability`, after E. Lapid, *On the Harish-Chandra Schwartz space of
`G(F) \ G(𝔸)`* (2013), §2.
