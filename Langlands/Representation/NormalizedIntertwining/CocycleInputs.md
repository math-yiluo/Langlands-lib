# Inputs of the cocycle relation of the normalized intertwining operators

This module states three propositions. Together they split the cocycle relation
`NormalizedCocycleStatement` (module
`Langlands.Representation.NormalizedIntertwining.Cocycle`), the relation (1) of
Mœglin–Waldspurger 1989, §I.1, into an analytic input on convergent integrals, a rank-one
input and a reduction.

## Setting and notation

`F : PadicField p` carries its canonical topological datum, `ψ` is a unitary additive
character of `F`, and `ν ∈ LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ`
is a Haar measure on `F` self-dual for `ψ`. `B` is a block shape `N = N_1 + ⋯ + N_m` with
positive block sizes, and `π = (π_1, …, π_m)` is a family of smooth representations of the
blocks `GL_{N_i}(F)` in the universe `max uF uV`. In the first two propositions, as in
`NormalizedCocycleStatement`, every `π_i` is assumed irreducible and admissible. The field
lives in the universe `uF` and the carriers in `max uF uV`, as in
`NormalizedCocycleStatement`.

The objects are those of the modules `Langlands.Representation.NormalizedIntertwining.Basic`,
`NormalizingFactor` and `Normalized`:

- for `σ ∈ S_m`, `σB`, `σπ` and `σs` are `permutedShape B σ`, `permutedBlocks σ π` and
  `permutedParameter σ s`, with `(σπ)_i = π_{σ⁻¹(i)}` and `(σs)_i = s_{σ⁻¹(i)}`;
- `I(π, s)` is the normalized induction of `π_1|det|^{s_1} ⊗ ⋯ ⊗ π_m|det|^{s_m}` from the
  standard upper block parabolic, and `InducedMap` is the space of intertwining maps between
  two such representations;
- `inv(σ) = {(i, j) : i < j, σ(j) < σ(i)}` is `permutationInversions m σ`, and the length of
  `σ` is `ℓ(σ) = #inv(σ)`;
- `IsIntertwiningIntegral μ σ π s A` says that `A : I(π, s) → I(σπ, σs)` is the standard
  intertwining integral `(A f)(g) = ∫_{N_σ} f(w_σ⁻¹ n g) dn` for the measure `μ` on the
  coordinates of `N_σ`, with `w_σ` the Tits lift `weylRepresentative B σ`. The integral is
  weak: against every smooth functional the scalar integral converges absolutely and gives
  the pairing with the value (Library: `StandardIntertwining.HasIntegral`). Below `μ` is
  always the measure of `ν` on the Borel sets of `F`;
- `RationalFamily`, `RationalFamily.denAt` and `IsNormalizedPresentation` are the rational
  presentations of families of intertwining maps in `q^{-s}`, the denominator `den(χ_s)` at
  `s`, and the property of presenting MW's normalized operator
  `N(σ, π, s) = r(σ, π, s)⁻¹ M(σ, π, s)`, with all denominators cleared.

## Statements

### `IntegralCocycleStatement`

Let `σ, σ' ∈ S_m` with `ℓ(σ'σ) = ℓ(σ) + ℓ(σ')`, and let `s ∈ ℂ^m`. Let

- `A₁ : I(π, s) → I(σπ, σs)`,
- `A₂ : I(σπ, σs) → I(σ'σπ, σ'σs)`, for the shape `σB`,
- `A₃ : I(π, s) → I(σ'σπ, σ'σs)`

be intertwining maps such that `A₁` is the convergent intertwining integral of `σ` on `π` at
`s`, `A₂` that of `σ'` on `σπ` at `σs`, and `A₃` that of `σ'σ` on `π` at `s`, all for the
self-dual measure. Then

`A₂ ∘ A₁ = A₃`,

that is, `M(σ', σπ, σs) M(σ, π, s) = M(σ'σ, π, s)` at every `s` where the three integrals
converge. The target shapes `σ'(σB)` and `(σ'σ)B` are equal by definition, and so are the
target blocks and parameters, so the two sides have the same type.

### `NormalizedAdjacentInverseStatement`

Let `i, j` be blocks with `j = i + 1` and let `t = (i j)` (Mathlib's `Equiv.swap i j`), the
transposition of two adjacent blocks. Let `P₁` present `N(t, π, ·)`, `Q` present
`N(t, tπ, ·)` (for the shape `tB` and the blocks `tπ`) and `P₃` present `N(t·t, π, ·)`, all
three in the sense of `IsNormalizedPresentation`. Then for every `s ∈ ℂ^m`

`den₃(χ_s) • Q.num(ts) ∘ P₁.num(s) = (den₁(χ_s) den_Q(χ_{ts})) • P₃.num(s)`

as maps `I(π, s) → I(ttπ, tts)`. Where the three denominators do not vanish this is

`N(t, tπ, ts) ∘ N(t, π, s) = N(t², π, s)`.

This is `NormalizedCocycleStatement` with `σ = σ' = t`, written out. The permutation
`t·t` is the identity, but it is kept in the form `Equiv.swap i j * Equiv.swap i j`, so that
the types of `P₁`, `Q` and `P₃` are exactly those of the general statement. Mathematically
`inv(t·t)` is empty, so `r(t·t, π, s) = 1` and `N(t·t, π, s)` is `M(1, π, s)`, the identity
of `I(π, s)` (the integral over the trivial group, with `w_1 = 1`). So the statement says
`N(t, tπ, ts) N(t, π, s) = 1`. This module does not prove that description of `N(t·t, π, ·)`.

### `NormalizedCocycleReductionStatement`

The implication

`UnnormalizedPresentationExistence → InversionPairFactorsExistence →
IntegralCocycleStatement → NormalizedAdjacentInverseStatement → NormalizedCocycleStatement`,

all at the universes `uF, uV`. The first two hypotheses are the Library's existence
statements: every `M(σ, π, ·)` has a presentation for the self-dual measure (module
`UnnormalizedExistence`), and the Rankin–Selberg pair factors of the pairs `π_i × π̃_j`,
`(i, j) ∈ inv(σ)`, exist (module `PairFactorExistence`).

## Sources

- C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22
  (1989), §I.1, printed p. 607: the normalization `N(σ, π, s) = r(σ, π, s)⁻¹ M(σ, π, s)`
  with `F` carrying the Haar measure self-dual for `ψ`, and the property (1):
  `N(σ', σπ, σs) N(σ, π, s) = N(σ'σ, π, s)` for `σ, σ' ∈ S_m`. On printed p. 608 MW refer
  for (1) to Shahidi [Sh 1], Theorem 3.1, to [Sh 2], Theorem 5.1, and to Arthur [A, 2],
  Theorem 2.1. `NormalizedAdjacentInverseStatement` is (1) for `σ = σ' = t`, and
  `NormalizedCocycleReductionStatement` concludes (1) in general.
- J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques, d'après
  Harish-Chandra*, J. Inst. Math. Jussieu 2 (2003), §IV.1, item (12), printed p. 283: for
  parabolics `P, P', P''` with Levi `M` and `d(P', P) = d(P', P'') + d(P'', P)`,
  `J_{P'|P}(π) = J_{P'|P''}(π) J_{P''|P}(π)`. Waldspurger notes that this was proved in the
  course of the proof of Théorème IV.1.1, where the integral over `U' ∩ Ū` is written as an
  iterated integral over `U'' ∩ Ū` and `U' ∩ Ū''` (printed p. 279). His operators "defined by
  convergent integrals" (printed pp. 277–278) are weak integrals, absolutely convergent
  against every smooth vector of the contragredient, as in the Library.
- F. Shahidi, *Local coefficients and normalization of intertwining operators for GL(n)*,
  Compositio Math. 48 (1983), 271–295 (MW's [Sh 1]), §3, printed pp. 288–289. For an
  irreducible unitary generic representation `π` of a standard Levi and `w` in the relevant
  Weyl set, Shahidi normalizes the intertwining operator by the local coefficient and
  L-functions, `𝒜(0, π, w) = r(π, w, χ) A(0, π, w)` ((3.2)–(3.3)). Theorem 3.1 (a) gives
  `𝒜(0, w(π), w⁻¹) 𝒜(0, π, w) = 1`, and Theorem 3.1 (c) gives, for `𝒜(ν, π, w)` meromorphic
  in `ν` and every decomposition `w = w₁w₂`, the functional equation
  `𝒜(ν, π, w) = 𝒜(w₂(ν), w₂(π), w₁) 𝒜(ν, π, w₂)` (3.4). For `w = t`, so `w⁻¹ = t`,
  Theorem 3.1 (a) is the rank-one relation `N(t, tπ, ·) N(t, π, ·) = 1` in Shahidi's
  normalization, and (3.4) is the composition law of which it is a case.

## Remarks

### The integral identity and Waldspurger's (12)

- Take `P = P_B`, `P'' = w_σ⁻¹ P_{σB} w_σ` and `P' = w_{σ'σ}⁻¹ P_{(σ'σ)B} w_{σ'σ}`, all with
  the Levi of `B`; the roots of `P''` are the pairs `(i, j)` of blocks with `σ(i) < σ(j)`.
  Hence `d(P'', P) = ℓ(σ)`, `d(P', P'') = ℓ(σ')` and `d(P', P) = ℓ(σ'σ)`, and the length
  condition is Waldspurger's condition on `d`. The Markdown of the Basic module explains
  that the Tits lifts satisfy `w_{σ'} w_σ = w_{σ'σ}` when the lengths add (checked by
  computation, not stated as a Lean theorem). With it, after transport by the Weyl
  representatives, `J_{P''|P}`, `J_{P'|P''}` and `J_{P'|P}` are `M(σ, π, s)`,
  `M(σ', σπ, σs)` and `M(σ'σ, π, s)`.
- When the lengths add, `inv(σ'σ)` is the disjoint union of `inv(σ)` and of the pairs
  `(σ⁻¹(a), σ⁻¹(b))` with `(a, b) ∈ inv(σ')`, and `N_{σ'σ}` is the product of `N_{σ'}` and of
  the conjugate `w_{σ'} N_σ w_{σ'}⁻¹`. Under this product the coordinate measures match. So
  `A₂(A₁ f)` is an iterated integral of the integrand of `A₃ f`. Against a smooth functional
  that integrand is absolutely integrable, because `A₃` is a convergent integral, and
  Fubini's theorem gives `A₂ A₁ f = A₃ f`. This is why the proposition asserts the identity
  at every `s` where the three integrals converge. Waldspurger states (12) for his rational
  operators. By his Théorème IV.1.1, the source of `UnnormalizedPresentationExistence`, all
  three integrals converge on a cone `Re(s_i - s_j) > c` for `(i, j) ∈ inv(σ'σ)`, so the
  hypotheses can be satisfied.
- Waldspurger's (12) holds for any admissible representation of finite length of the Levi.
  The proposition is stated for irreducible admissible blocks, the setting of the other
  statements of these modules.

### The rank-one relation and Shahidi's Theorem 3.1

- Shahidi normalizes by local coefficients, for unitary generic `π`, while MW normalize by
  the factor `r(σ, π, s)` built from Rankin–Selberg L- and ε-factors, for all irreducible
  blocks, with `F` carrying the self-dual measure. For (1) MW cite Shahidi's Theorem 3.1
  together with Shahidi 1984, Theorem 5.1, and Arthur 1989, Theorem 2.1 (printed p. 608).
  The proposition is MW's relation (1) for `σ = σ' = t` in MW's normalization, the
  analogue of Theorem 3.1 (a) for `w = t`.
- It is the input that carries Shahidi's theory: it compares the composite of two
  rank-one intertwining integrals with the product `r(t, tπ, ts) r(t, π, s)` of two
  normalizing factors. The Markdown of the Basic module explains that, with the Tits lifts
  of `weylRepresentative`, the composite of the two integrals carries the central-character
  sign of the functional equation of the pair ε-factors that this product contains.
- The hypothesis `j = i + 1` makes `t` a simple reflection: `inv(t) = {(i, i + 1)}` and
  `ℓ(t) = 1`.

### The reduction

The reduction rests on the following argument.

1. Uniqueness. Two presentations of `M(σ, π, ·)` for the self-dual measure agree with the
   convergent integral on a nonempty open cone of parameters. Their cleared numerators act
   on the compact chart with coefficients that are Laurent polynomials in the `q^{-s_i}`,
   so agreement on an open set gives the cleared identity at every `s`. The pair factors
   are unique (`IsLanglandsPairLPolynomial.unique` and `IsLanglandsPairEpsilonFactor.unique`),
   so the same holds for two presentations of `N(σ, π, ·)`.
2. Existence. From the two existence statements, a presentation of `M(σ, π, ·)` multiplied
   by `normalizingDenominator` and with its denominator multiplied by
   `normalizingNumerator`, both Laurent polynomials in the `q^{-s_i}`, presents
   `N(σ, π, ·)`.
3. Length-additive pairs. Let `ℓ(σ'σ) = ℓ(σ) + ℓ(σ')`. On the cone `Re(s_i - s_j) > c`,
   `(i, j) ∈ inv(σ'σ)`, the presentations of `M(σ, π, ·)`, `M(σ', σπ, ·)` (at `σs`) and
   `M(σ'σ, π, ·)` are regular and their values are the convergent integrals, so
   `IntegralCocycleStatement` gives `M(σ', σπ, σs) M(σ, π, s) = M(σ'σ, π, s)` there, and
   analytic continuation gives the cleared identity at every `s`. By the decomposition of
   `inv(σ'σ)` above, the pair `(a, b) ∈ inv(σ')` for the blocks `σπ` at `σs` contributes
   the factors of `π_{σ⁻¹(a)} × π̃_{σ⁻¹(b)}` at `s_{σ⁻¹(a)} - s_{σ⁻¹(b)}`, which are those of the
   pair `(σ⁻¹(a), σ⁻¹(b))` of `inv(σ'σ)`. So `r(σ'σ, π, s) = r(σ', σπ, σs) r(σ, π, s)`, and the
   normalized relation holds for length-additive pairs.
4. Induction on `ℓ(σ)`. For `σ = 1` the pair is length-additive. Otherwise write `σ = tσ₀`
   with `t` an adjacent transposition and `ℓ(σ₀) = ℓ(σ) - 1`, so that
   `N(σ, π, s) = N(t, σ₀π, σ₀s) N(σ₀, π, s)`. If `ℓ(σ't) = ℓ(σ') + 1`, combine `N(σ')` with
   `N(t)` by step 3 and apply the induction hypothesis to `σ't` and `σ₀`. If
   `ℓ(σ't) = ℓ(σ') - 1`, write `σ' = σ''t` with `ℓ(σ'') = ℓ(σ') - 1`. Then
   `N(σ') = N(σ'') N(t)` by step 3, and `N(σ') N(σ)` is `N(σ'') N(t) N(t) N(σ₀)`. The
   rank-one relation, for the blocks `σ₀π`, replaces `N(t) N(t)` by `N(t·t)`. Step 3 for the
   pair `(t·t, σ'')`, with `ℓ(t·t) = 0`, combines `N(σ'')` and `N(t·t)` into
   `N(σ''·t·t)`, and `σ''·t·t = σ''`. The induction hypothesis then applies to `σ''` and
   `σ₀`, since `σ''σ₀ = σ'σ`.

Each step multiplies cleared identities and removes the extra denominators by density of
the points where they do not vanish, as in the Remarks of the Markdown of the Cocycle
module.

## Scope

This module states the three propositions and proves none of them. It introduces no
definitions besides them.
