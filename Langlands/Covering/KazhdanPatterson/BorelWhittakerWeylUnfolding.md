# Twisted unfolding of one Weyl term on the upper unitriangular domain

The module `Langlands.Covering.KazhdanPatterson.BorelWhittakerWeylUnfolding` handles one Bruhat
cell in the unfolding of a Whittaker coefficient. It also contains the two character integrals
that decide which cell survives. This is the step in Kazhdan and Patterson, *Metaplectic forms*,
§II.2, printed p. 120: "Using the non-degeneracy of `e` and the Bruhat decomposition".

## The twist

`simpleRootTwist ψ x` is the complex number `ψ(-∑ᵢ x_{i,i+1}) = ψ̄(∑ᵢ x_{i,i+1})` for
`x ∈ N(𝔸_K)`. The module proves:

- it is multiplicative (`simpleRootTwist_mul`, by `simpleRootEntrySum_mul`);
- it equals `1` on `N(K)` when `ψ` is trivial on `K` (`simpleRootTwist_rational`);
- it has norm `1` (`enorm_simpleRootTwist`);
- it is continuous for continuous `ψ` (`continuous_simpleRootTwist`).

## A vanishing lemma

`setIntegral_fundamentalDomain_eq_zero` works in a group `G` with a left and right invariant
measure `ν`, a countable subgroup `Γ` and a fundamental domain `D` of `Γ`. Let `c` be left
invariant under `Γ` with `c(x h₀) = c(x) z` for some `h₀` and some `z ≠ 1`. Then
`∫_D c dν = 0`.

The translate `D h₀` is another fundamental domain, and `c` is `Γ`-invariant. So the integral of
`c` over `D` equals its integral over `D h₀`. Right translation by `h₀` preserves `ν`, so
`I = I z`, and `z ≠ 1` gives `I = 0`.

## Permutations without a preserved simple root

`exists_simpleRoot_weylPlusPattern`: a permutation `v` of `Fin r` other than the reversal
`Fin.revPerm` has consecutive indices `i`, `i + 1` with `v i < v (i + 1)`. Equivalently,
`weylPlusPattern v` contains the pair `(i, i + 1)`.

Otherwise `v` is strictly decreasing on consecutive indices, hence strictly antitone. Then
`v ∘ rev` is strictly monotone, hence the identity (`StrictMono.eq_id`), so `v = Fin.revPerm`.

## The unfolding of one cell

`borelWeylUnfolding_twisted` is the twisted form of the Library theorem `borelWeylUnfolding`
(module `Langlands.Covering.BorelPatternUnfolding`). Fix a permutation `v` and a covolume-one
Haar measure `μ` on `𝔸_K`. Let `H = WeylPlus (𝔸_K) v` and `V = WeylMinus (𝔸_K) v` be the plus
and minus subgroups of `N(𝔸_K)`. Let `D`, `D_H` be the rational pattern domains of `N` and `H`,
with pattern measures `ν`, `ν_H`, `ν_V`. Assume:

- `f` is a measurable function on `N(𝔸_K)`;
- `c` is a function on `H` with `f(h x) = c(h) f(x)`;
- `c = 1` on the rational points of `H`;
- the periodization of `‖f‖` over the rational minus group has finite integral over `D`.

Then

    ∫_D ∑_{q ∈ V(K)} f(q x) dν(x) = (∫_{D_H} c dν_H) · ∫_V f(y) dν_V(y).

The proof follows `borelWeylUnfolding`. It restates three private lemmas of
`Langlands.Covering.BorelPatternUnfolding`: `borelWeylDomain_strict`, `measurable_borelWeylDomain`
and `fullPatternDomain_strict`. With them, the domain `borelWeylDomain K v` (the points whose
factorization `N = H V` has its `H` factor in `D_H`) is a measurable fundamental domain of `H(K)`,
and `D` is one of `N(K)`.

The function `f` is invariant under `H(K)` because `c` is trivial there. The countable unfolding
`EisensteinConstantTerm.integral_unfold` turns the left side into the integral of `f` over the
union of the `V(K)` translates of `D`. That union is a second fundamental domain of `H(K)`, so the
integral equals the integral over `borelWeylDomain K v`.

The factorization is measure preserving (`measurePreserving_borelWeylFactorization`) and carries
`borelWeylDomain K v` to `D_H × V`. There the integrand is `c(h) f(y)`, and `integral_prod_mul`
splits it.

## The character integrals

Let `D_H` be the plus domain of `v`, `μ` a covolume-one Haar measure and `ψ` a character of
`𝔸_K`.

- `simpleRootEntrySum_weylPlus_single`: the plus-pattern matrix with one coordinate `t` at a
  consecutive pair has first-superdiagonal sum `t`.
- `setIntegral_simpleRootTwist_weylPlus_eq_zero`: assume `ψ` is trivial on `K` and not trivial,
  and `weylPlusPattern v` contains a pair `(i, i + 1)`. Choose `a` with `ψ(a) ≠ 1`, and let `h₀`
  be the plus-pattern matrix with the single coordinate `-a` at `(i, i + 1)`. Then
  `simpleRootTwist ψ (h h₀) = simpleRootTwist ψ h · ψ(a)` with `ψ(a) ≠ 1`. The function
  `simpleRootTwist ψ` is invariant under the rational plus group. The pattern measure is left and
  right invariant (`patternAdeleMeasure_isMulLeftInvariant`, `_isMulRightInvariant`). The
  vanishing lemma gives `∫_{D_H} ψ̄(∑ᵢ h_{i,i+1}) dν_H(h) = 0`.
- `simpleRootTwist_weylPlus_of_forall` and `setIntegral_simpleRootTwist_weylPlus_eq_one`: if
  `weylPlusPattern v` contains no consecutive pair, every plus-pattern matrix has zero entries on
  the first superdiagonal. The twist is then identically `1`, and `D_H` has mass one
  (`patternAdeleMeasure_domain`), so the integral is `1`.
