# Uniqueness and `θ`-stability of the regular unitary representations of `GL_n(ℂ)`

Module: `Langlands.Representation.RealReductive.ComplexRegularUnitaryUniqueness`, namespace
`Langlands.RealReductive.ComplexGroupGK`.

`κ` is strictly decreasing and integral, `wt = baseChangeWeight κ = (-w₀κ, κ)`.

## Results

* `exists_highestWeight_witness`: a finite-dimensional irreducible representation of
  `𝔤𝔩_n(ℂ) × 𝔤𝔩_n(ℂ)` with a highest weight vector of weight `(-w₀κ, κ)`.
  * For `n ≥ 1` it is the Library's tensor model `UnitaryEulerPoincare.tensorLie κ'` with
    `κ' = -w₀κ`, of highest weight `(κ', -w₀κ') = (-w₀κ, κ)`.
  * For `n = 0` it is the trivial representation on `ℂ`.
* `principalSeries_intertwines`, `gkLie_intertwines`: the compatibilities of
  `ComplexRegularUnitaryPrincipalSeriesStatement` mean that the equivalence intertwines
  `kRep P` and `gkLie P`.
* `regularUnitary_unique`: two unitary irreducible representations with the infinitesimal
  character of `wt` are unitarily equivalent. Both `U(n)`-finite modules are isomorphic to the
  same principal series (`complexRegularUnitaryPrincipalSeries`), and
  `exists_unitary_equiv_of_gk` applies.
* `lift_comp_map`, `lift_twistHarris_centralElement`: the central elements of the factor `b` act
  through `π ∘ twistHarris` by the upper character of `-w₀ (wt (!b))`
  (`upperCharacter_twist`). For `wt = (-w₀κ, κ)` this is `wt b` (`baseChangeWeight_twist`).
* `hasInfinitesimalCharacterOfWeight_twistRep`: `P ∘ θ` has the infinitesimal character of
  `wt`. Use `hasInfinitesimalCharacterOfWeight_of_block` with the witness above.
* `regularUnitary_twist`: `P` is unitarily equivalent to `P ∘ θ`. This is `regularUnitary_unique`
  applied to `P` and `twistRep`.
* `regularCharacter κ`: the characters of exponent `0` and weight `2λ_i`. The function
  `envelopingAction_regular` computes their central characters.
* `hasInfinitesimalCharacterOfWeight_of_model`: a representation whose `U(n)`-finite vectors are
  identified with the principal series of `regularCharacter κ`, compatibly with the Lie
  algebra actions, has the infinitesimal character of `wt`.

## Sources

The uniqueness and the stability under `θ` are part of Badulescu–Renard 2010, Theorem 7.2 and
Proposition 9.1, printed pp. 1130 and 1132, and of L. Clozel, *Représentations galoisiennes
associées aux représentations automorphes autoduales de GL(n)* (1991), (3.3)–(3.5), printed
p. 109. They are derived here from the principal-series theorem, without the classification of
the unitary dual.
