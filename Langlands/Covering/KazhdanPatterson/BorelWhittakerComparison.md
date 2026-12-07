# Twisted block averages and the upper unitriangular quotient integral

The module `Langlands.Covering.KazhdanPatterson.BorelWhittakerComparison` rewrites the Whittaker
coefficient `borelWhittakerCoefficient U ψ φ g` (module
`Langlands.Covering.KazhdanPatterson.KPThetaWhittakerStatement`) as one integral over a
fundamental domain of `N(K)` in `N(𝔸_K)`:

    ∫_{N(K) \ N(𝔸_K)} φ(n g) ψ̄(∑ᵢ n_{i,i+1}) dn.

The Whittaker coefficient is defined as iterated block averages against characters. This is the
integral that Kazhdan and Patterson, *Metaplectic forms*, §II.2, printed p. 120, write as
`∫_{N*_{+,k} \ N*_{+,𝔸}} ē(n) E(n) dn`.

## Entry sums on the first superdiagonal

For matrices over a commutative ring:

- `simpleRootEntrySum_eq_sum` writes `simpleRootEntrySum X` as one sum over the rows.
- `simpleRootEntrySum_map` and `blockSimpleRootEntry_map` commute these sums with ring maps.
- `simpleRootEntrySum_one`, `blockSimpleRootEntry_zero` and `blockSimpleRootEntry_add` give their
  values at the identity, at zero and on sums.
- `simpleRootEntrySum_congr`: matrices with the same first superdiagonal have the same sum.
- `simpleRootEntrySum_mul`: on upper unitriangular matrices the sum is additive. The
  `(i, i+1)` entry of `g h` is `g_{i,i+1} + h_{i,i+1}`, since no index lies strictly between
  `i` and `i + 1`.
- `continuous_blockSimpleRootEntry` and `continuous_simpleRootEntrySum`: both are continuous.
- `simpleRootEntrySum_blockUnipotent`: the block radical of shape `(a, b)` meets the first
  superdiagonal only in the entry `(a - 1, 0)` of its block. So the sum of the embedded block is
  `blockSimpleRootEntry X`.

## The characters

- `borelSimpleRootCharacter ψ` is the character `x ↦ ψ(∑ᵢ x_{i,i+1})` of `N(𝔸_K)`. It is
  continuous for continuous `ψ` (`continuous_borelSimpleRootCharacter`). It is trivial on `N(K)`
  when `ψ` is trivial on `K` (`borelSimpleRootCharacter_rational`).
- `blockSimpleRootCharacter ψ a b` is the character `X ↦ ψ(X_{a-1,0})` of the adelic block
  radical of shape `(a, b)`.

## The product cover

Let `p : E → GL_r(𝔸_K)` be a cover with rational lift `s` and unipotent lift family `U`. Let `ψ`
be a continuous character of `𝔸_K` trivial on `K`.

- `whittakerTwistFamily U ψ hψ hψK` is a unipotent lift family for the cover
  `E × S¹ → GL_r(𝔸_K)`, `(e, z) ↦ p(e)`, with rational lift `γ ↦ (s γ, 1)`. Its block lifts are
  the block lifts of `U` paired with `blockSimpleRootCharacter ψ a b`.
- `whittakerTwist Φ` is the function `(e, z) ↦ Φ(e) z⁻¹` on `E × S¹`.

`blockUnipotentAverage_whittakerTwist` shows that one block average on `E × S¹` of
`whittakerTwist Φ` is `whittakerTwist` of the twisted block average `blockWhittakerAverage u ψ Φ`.
Both are integrals over the same compact quotient, and the factor `ψ(X_{a-1,0})⁻¹` comes out of
the second coordinate. Induction along the list of cuts gives
`borelWhittakerCoefficient_eq_borelConstantTerm`:

    borelWhittakerCoefficient U ψ φ g
      = borelConstantTerm (whittakerTwistFamily U ψ hψ hψK) (whittakerTwist φ) (g, 1).

## The quotient integral

`borelWhittakerCoefficient_eq_patternIntegral` makes these assumptions:

- `E` has continuous multiplication;
- `l : N(𝔸_K) → E` is a continuous lift compatible with the block lifts of `U`
  (`IsCompatibleBorelLift`) that agrees with `s` on `N(K)`;
- `φ` is continuous and left invariant under `l(N(K))`.

Under these assumptions,

    borelWhittakerCoefficient U ψ φ g
      = ∫_{x ∈ D} φ(l(x) g) ψ(-∑ᵢ x_{i,i+1}) dν(x).

Here `D = patternAdeleDomain K fullUpperPattern fullUpperTransitive` is the fundamental domain
of `N(K)` in `N(𝔸_K)` built from the covolume-one domain of `K` in `𝔸_K`, and
`ν = patternAdeleMeasure … μ`.

The proof applies `borelConstantTerm_eq_patternIntegral` (module
`Langlands.Covering.GenuineBorelAverageComparison`) on the product cover. It takes the lift
`x ↦ (l(x), ψ(∑ᵢ x_{i,i+1}))` and the function `whittakerTwist φ`:

- this lift is compatible with `whittakerTwistFamily` by `simpleRootEntrySum_blockUnipotent`;
- it agrees with `γ ↦ (s γ, 1)` on `N(K)` because `ψ` is trivial on `K`;
- `whittakerTwist φ` is left invariant under its rational points.

At `(g, 1)` the integrand `φ(l(x) g) ψ(∑ᵢ x_{i,i+1})⁻¹` is the stated one.
