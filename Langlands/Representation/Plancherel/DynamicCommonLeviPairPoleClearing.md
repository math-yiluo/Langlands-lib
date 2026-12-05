# Common pole clearing for the two operators of a common-Levi pair

This module proves that one product of unitary root factors clears the
unitary poles of both compact standard integrals of a unitary common-Levi pair. Its
square divides the numerator of the inverse round-trip scalar. In
Waldspurger, *La formule de Plancherel pour les groupes p-adiques (d'après
Harish-Chandra)*, VI.4.1(ii), printed p. 312, the density `µ` vanishes along
each root hyperplane to an even order `n(α)`, and the products with exponents
`n(α)/2` make the intertwining operators holomorphic; Waldspurger proves this
with the argument of Corollary V.2.3, printed p. 294
(`waldspurger-2003-plancherel`). The module proves the consequence of this
used for pole clearing: the common clearing of the unitary poles of both
operators and the square
divisibility. It does not determine the orders exactly, and the quotient of
the numerator by the square may still vanish. The Lean proof chooses the
product from the operator side (`RationalUnitaryNormPoleClearing`).

## The compact picture as a normed space

For a semidirect decomposition `P = M U` of a locally compact second
countable nonarchimedean group, a compact open `K`, and a smooth
representation `A` of `M` with an invariant positive definite form `b`,
`CompactPictureNormed h K hK A b` is the compact picture with the
inner-product-space structure of the Library's pairing core
`compactPictureInnerCore`. `toNormed` is the identity linear equivalence
onto it.

- `norm_toNormed_sq`: `‖w‖² = |(w, w)|`, because the pairing is a nonnegative
  real number on the diagonal (`compactPictureHermitianPairing_self`).
- `norm_pairing_smul`: `|(c w, c w)| = |c|² |(w, w)|`.

## The norm identities

`exists_pairNormIdentities` works in the setting of
`DynamicCommonLeviPairNormIdentity`. The cocharacters `ψ`, `ψ'` have the
centralizer of `χ`, their radicals meet trivially, the modular characters
are inverse on `M(F)`, and `K` is stable under both Levi projections. Let
`Y` be an admissible representation of `M(F)` with an invariant positive
definite form, and let `p₁`, `p₂` be full-domain continuations of the
compact integrals from `P(ψ)` to `P(ψ')` and back. Each has a nonempty open
subset of its full domain. Assume:

- `pres₁`, `pres₂` are unitary pole presentations
  (`RationalOperatorPolePresentation`) of `p₁` and `p₂`.
- The regular functions `a`, `b` satisfy `b ≠ 0`. Wherever `p₁`, `p₂` and `b`
  are regular, both continued round trips `p₂ ∘ p₁` and `p₁ ∘ p₂` are the
  scalar `a / b`.
- The regular functions `n`, `d` satisfy `n a = d b`, with `d` free of unitary
  zeros. So `n / d` presents the inverse round-trip scalar.

Then there is a dense set `D` of unitary parameters where `n`, `b`, the two
continuation denominators and the two presentation denominators are nonzero,
and where

```text
|n(y)| ‖N₁(y) v‖² = |d(y)| |b₁(y)|² |(v, v)|,
|n(y)| ‖N₂(y) w‖² = |d(y)| |b₂(y)|² |(w, w)|
```

in the normed models, for the presentation numerators `Nᵢ` and denominators
`bᵢ`. Here `n ≠ 0` because `n a = d b` with `d` and `b` nonzero.

## One product for both operators

`exists_pairPoleClearing`: under the same hypotheses, let moreover `v₀` be a
nonzero compact vector of `Y`. Then there are a list of unitary
basis-coordinate poles with product `Q` and polynomial operators `N₁`, `N₂`
such that

```text
U₁ · Q · (numerator of pres₁) = (denominator of pres₁) · N₁,
U₂ · Q · (numerator of pres₂) = (denominator of pres₂) · N₂,
Q² ∣ n,
```

where `U₁`, `U₂` are the remainders of the two pole factorizations, which have
no unitary zeros. So `Q · p₁` and `Q · p₂` are regular at every unitary
parameter, and `n / Q²` is a regular function. Moreover `|Q|² |d| ≤ C |n|` at
every unitary parameter for some `C ≥ 0`.

Proof of the norm identities. The product of `n`, `b`, the two continuation
denominators and the two presentation denominators is nonzero, so its
nonvanishing set `D` is dense in the unitary group
(`ActualCommonLeviV3.dense_rationalUnitaryRegularRestriction_ne_zero`).
Let `y ∈ D`. Then `y† = y` (`unramifiedConjInv_eq_self_of_mem_unitary`), and
`continuedOperator_pairing_self` gives `(p₁(y) v, p₁(y) v) = s (v, v)` with
`s = a(y) / b(y)`. It gives the same identity for `p₂`, with the roles of `ψ`
and `ψ'` exchanged. The cross identity of a presentation writes its numerator
at `y` as its denominator times the continued operator. With
`|n(y)| |s| = |d(y)|` this gives

```text
|n(y)| ‖N₁(y) v‖² = |d(y)| |b₁(y)|² |(v, v)|
```

in the normed model, and the same identity for the second family.

Proof of the clearing. `exists_unitaryPoleClearing_of_normIdentity` gives `Q`
and `N₁` with `Q² ∣ n`. `exists_unitaryPoleClearing_of_comparison`, at the
vector `v₀`, clears the unitary poles of the second family with the same
`Q`.
`exists_sq_bound_of_clearing` (`RationalUnitaryClearingCriterion`), at `v₀`,
gives the bound. The identity map back from the normed models gives the stated
operators.

## A given product clears both operators

`exists_pairPoleClearing_of_sqBound`: in the setting of the norm identities,
let `Q` be a regular function with `|Q|² |d| ≤ C |n|` at every unitary
parameter. Then there are polynomial operators `N₁`, `N₂` with
`U₁ · Q · (numerator of pres₁) = (denominator of pres₁) · N₁` and the same for
the second presentation, so the cleared quotients `N₁ / U₁` and `N₂ / U₂` are
regular at every unitary parameter. The proof applies
`exists_unitaryPoleClearing_of_sqBound` to each norm identity. This lets the
product obtained for one pair clear the unitary poles of another pair with the
same density.
