# Regular highest weight from the induced complex-place parameters in Proposition 4.8

Module `Langlands.Global.Arithmetic.HarrisProposition48RegularHighestWeightProof`.
The helper lemmas are in namespace
`Langlands.Global.Harris.InducedParameterRegularHighestWeight`, and the main theorem is in
`Langlands.Global.Harris`.

The theorem `Langlands.Global.Harris.proposition48InducedParameterRegularHighestWeight.{uF}`
proves the published statement
`Langlands.Global.Harris.Proposition48InducedParameterRegularHighestWeightStatement.{uF}` from
module `HarrisProposition48RegularHighestWeightStatement`. The universe `uF` is arbitrary and no
hypothesis is added. The archimedean bridge enters as the theorem
`cuspidalComplexParameterBridgeTC.{0}` (`Langlands/Automorphic/CuspidalComplexParameterBridgeProof.lean`),
at universe `0` because the fields of a `Proposition48Problem` lie in `Type`. The proof uses only
`propext`, `Classical.choice` and `Quot.sound`.

## The statement

Let `Q : Proposition48Problem` have a character `ξ = Q.ξ` of `E' = Q.E'` with three properties:

- `IsAlgebraicAfterTwist ([E' : E] - 1) ξ`;
- `IsRelativelySpaced E ξ`: for every place `τ` of `E`, distinct places `w ≠ w'` of `E'` above
  `τ` and every integer `k` with `|k| ≤ 1`, the components of `ξ` at `w` and `w'`, read on
  `E_τˣ` through the completion maps, are not related by the factor `rotation E τ ^ k`, where
  `rotation E τ x = z / z̄` for the coordinate `z` of `x`;
- `IsConjugateInverse ξ`.

Then every cuspidal class `c` of `GL_(r+1)` over `E = Q.E` with
`Q.HasInducedComplexPlaceParameters c` has regular highest weight
(`c.HasRegularHighestWeight`, `Langlands/Automorphic/RegularHighestWeight.lean`).

## The proof

Write `n = [E' : E]` and `a = n - 1`. The fields `E` and `E'` are CM, so every infinite place is
complex. The first half of the computation reuses the public lemmas of
`Langlands.Global.Harris.InducedParameterRegularAlgebraic`
(`Langlands/Global/Arithmetic/HarrisProposition48InducedParameterRegularAlgebraicProof.lean`):
`characterData_of_twist_conj`, `exists_units_map_extensionEmbedding`,
`infiniteComponent_mul_norm_pow`, `infiniteComponent_of_coordinate_conj`,
`infiniteComponent_completionMap`, `card_infinitePlacesAbove_eq_finrank` and
`complexPlaceLanglandsSum_singleton`.

### Sorting spaced exponents

`exists_strictAnti_shift`: let `f : Fin n → ℂ` have `f i = p i + (n - 1)/2` with integers
`p i` such that `p i ≠ p j + k` for `i ≠ j` and `|k| ≤ 1`. Then there is a strictly decreasing
`μ : Fin n → ℤ` such that `List.ofFn f` is a permutation of
`List.ofFn (fun i => μ i + rho n i)`, where `rho n i = (n - 1)/2 - i`.

The case `k = 0` makes `p` injective. Let `σ` be the permutation that sorts `p` in decreasing
order (Mathlib's `Tuple.sort` for the order dual), so `p ∘ σ` is strictly decreasing, and put
`μ i = p (σ i) + i`. Then `μ i + rho n i = f (σ i)`, which gives the permutation
(`Equiv.Perm.ofFn_comp_perm`). For consecutive indices, `p (σ (i+1)) < p (σ i)` and the case
`k = 1` excludes `p (σ i) = p (σ (i+1)) + 1`; so `p (σ (i+1)) + 2 ≤ p (σ i)`, that is
`μ (i+1) < μ i` (`Fin.strictAnti_iff_succ_lt`). The construction is that of the dominant
weights in `Langlands/Automorphic/ComplexPlaceDominantWeights.lean`; the spacing turns
nonincreasing into strictly decreasing.

### Characters of exponent zero

- `div_star_eq_sq`: for `z ≠ 0`, `z / z̄ = (z / |z|)²`, since `z z̄ = |z|²`.
- `character_eq_mul_div_star_zpow`: if character data `d`, `d'` have exponent `0` and
  `weight d = weight d' + 2k`, then `d(z) = d'(z) · (z / z̄)^k` for all `z ∈ ℂˣ`. Both
  characters are `z ↦ (z / |z|)^weight`, and `(z / |z|)^(2k) = (z / z̄)^k` by the previous line.

### The highest weights of the induced parameter

`exists_strictAnti_matchesHighestWeight`: fix a complex place `v` of `E`, an enumeration
`e : Fin d ≃ InfinitePlacesAbove E' v` and actual parameters `dξ w` of `ξ`. Then there are
strictly decreasing `μz, μz̄ : Fin d → ℤ` such that the Langlands sum over `e` of the singletons
`[dξ w]` satisfies `MatchesHighestWeight d _ μz μz̄`
(`Langlands/Automorphic/ComplexPlaceParameterWeights.lean`).

1. `d = n`, by the place count `card_infinitePlacesAbove_eq_finrank`.
2. As in the regular-algebraic proof, for each `w` the twisted algebraicity and conjugate
   inversion at `w` give, through `characterData_of_twist_conj`, that `dξ w` has exponent `0`,
   weight `p - q` and `p + q = a`.
3. The transported parameter `T w = normParameter v w (dξ w)` (which is `dξ w` or its
   conjugate, of negated weight) has exponent `0` and weight `a - 2 m_w` for an integer `m_w`.
   By `infiniteComponent_completionMap`, the component of `ξ` at `w`, read on `E_vˣ`
   through the completion map, has the character of `T w` in the coordinate of `v`.
4. *Spacing.* Let `w ≠ w'` and `|k| ≤ 1`, and suppose `m_w = m_w' + k`. Then
   `weight (T w) = weight (T w') + 2(-k)`, so by `character_eq_mul_div_star_zpow` the
   component at `w` equals the component at `w'` times `rotation E v ^ (-k)` at every point of
   `E_vˣ`. Since `|-k| ≤ 1`, this contradicts `IsRelativelySpaced`. So `m_w - m_w' ∉ {-1, 0, 1}`.
5. The Langlands sum is `List.ofFn (T ∘ e)`, of length `d`. The `z`-exponent of `T w` is
   `weight/2 = -m_w + (d - 1)/2` and its `z̄`-exponent is
   `-weight/2 = (m_w - a) + (d - 1)/2`, using `d - 1 = a`. Both integral parts are spaced by
   step 4 and injectivity of `e`, and `exists_strictAnti_shift` gives `μz` and `μz̄`.

### The main theorem

Choose a representative `S` of `c`, and choose for each complex place `v` the list `ds v` given
by `HasInducedComplexPlaceParameters`. The second conjunct of `cuspidalComplexParameterBridgeTC`
(`CuspidalComplexParameterInfinitesimalCharacterTCStatement`) provides the unique character `θ`
of the enveloping center that matches `ds` (`ComplexPlaceParameter.MatchesInfinitesimalCharacter`),
and shows that `S` has infinitesimal character `θ`.

Fix `v`. The list `ds v` is a permutation of the Langlands sum over an enumeration
`Fin d ≃ InfinitePlacesAbove E' v`. The length clause of `HasComplexPlaceParameter` gives
`length (ds v) = r + 1`, and the Langlands sum has length `d`, so `d = r + 1`. The previous
lemma and `matchesHighestWeight_iff_of_perm` give strictly decreasing integral `μz v` and
`μz̄ v` with `MatchesHighestWeight (r + 1) (ds v) (μz v) (μz̄ v)`.

Define the integral weight `ν` on the embedding indices by `ν (v, false) = μz v` and
`ν (v, true) = μz̄ v` at a complex place `v`, and `ν i = -i` at a real index; `E` has no real
place, and the value there is chosen only to be strictly decreasing. Let
`ψ = globalHighestWeightCharacter E (r + 1) ν`
(`Langlands/Global/ComplexEmbeddingHighestWeight.lean`), which is the character of highest
weight `ν` by `isHighestWeightCharacter_globalHighestWeightCharacter`. Then `ψ` matches `ds`, so
`ψ = θ` by the uniqueness in the bridge. Hence `θ` satisfies
`ArchimedeanGL.IsRegularHighestWeightCharacter` with the weight `ν`, `S` has regular highest
weight, and `isoClass_hasRegularHighestWeight_iff` gives `c.HasRegularHighestWeight`. The first
and third conjuncts of the bridge (parameter existence and the regular-algebraic comparison) are
not used.

## Relation to the sources

The statement is a derived interface; the proof implements the computation recorded under
"Why it holds" in the paired Markdown of the statement module:

- the length clause fixes the rank `r + 1 = n`;
- conjugate inversion kills the polar exponents;
- the twist of parity `n - 1` puts the exponents in `(n - 1)/2 + ℤ`;
- `IsRelativelySpaced`, read through the orientation of `complexPlaceParameterTransport`,
  puts distinct exponents at distance at least `2`;
- sorting the exponents in decreasing order and subtracting `ρ` gives a strictly decreasing
  integral highest weight at both embedding indices of each complex place.

The sources say where the conclusion is used:

- G. Henniart, *Sur la conjecture de Langlands locale pour GL_n*, J. Théor. Nombres Bordeaux
  13 (2001), §5.5, Théorème 5.5 (printed p. 179), hypothesis (ii), algebraic and regular at
  infinity, under which the theorem of Clozel and Kottwitz with multiplicity is applied; §5.10
  (printed p. 181) applies it in the descent step. The Library's form of this theorem,
  `Harris1998Theorem12CuspidalMultiplicityStatement`
  (`Langlands/Galois/Harris1998MultiplicityStatement.lean`), assumes regular highest weight.
- M. Harris, *The local Langlands conjecture for GL(n) over a p-adic field, n < p*, Invent.
  Math. 134 (1998), Proposition 4.8 (stated on printed p. 201, proved on pp. 201–203): the
  class constructed there is a weak automorphic induction of `ξ`, and the statement concerns
  classes with the archimedean parameters of such an induction.
