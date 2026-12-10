# The four parts imply the characters of induced representations on Cartan subgroups

The module `InducedCartanCharacterReductionProof` proves
`InducedCartanCharacterReductionStatement R` for every real reductive group `R`
(`inducedCartanCharacterReduction`). Suppose four statements hold:

* the normalized induced representation of a nonzero representation of `M` is nonzero
  (`NormalizedInductionNontrivialStatement`);
* the induced character formula holds in distribution form
  (`InducedCharacterDistributionStatement`);
* the `MA`-classes in a regular `⁰G`-class have a finite set of representatives
  (`LeviClassRepresentativesStatement`);
* the inducing character term is invariant under conjugation by `MA`
  (`InducingCharacterTermInvarianceStatement`).

Then `InducedCartanCharacterStatement R` (item S14.6 of the
[real reductive groups design](../../../notes/representation/real-reductive-groups-design.md))
holds, at the same universes. The page of `InducedCartanCharacterReductionStatement` explains the
four statements and the induced class function `Θ_ind = P.inducedCharacter Θ_δ ν`. This module
proves only the implication. It does not prove any of the four statements.

## The induced class function

Write `F` for the term `inducingCharacterTerm Θ_δ ν` on `MA`, and assume `F` is invariant under
conjugation by `MA`.

* `IsLeviClassRepresentatives.conj` and `isLeviClassRepresentatives_conj_iff`: a set of
  representatives for `h` is one for every `⁰G`-conjugate `y h y⁻¹`, because the two elements
  have the same `⁰G`-conjugates.
* `sum_eq_of_isLeviClassRepresentatives`: two sets of representatives `s`, `s'` for `h` give the
  same sum of `F`. Each element of `s` is `MA`-conjugate to exactly one element of `s'`, where
  `F` takes the same value. The proof rewrites each term of the sum over `s` as a sum over `s'`
  with a single nonzero entry (`sum_ite_eq_of_existsUnique`), exchanges the two sums, and
  collapses the result in the same way.
* `eq_empty_of_isLeviClassRepresentatives`: if no conjugate of `h` lies in `MA`, the only set of
  representatives is empty.
* `inducedCharacter_eq`: at a regular `g` with a set of representatives `s`,
  `Θ_ind(g) = |D_G(g)|^{-1/2} Σ_{x ∈ s} F(x)`. This holds because the set chosen in the
  definition gives the same sum.
* `inducedCharacter_eq_zero`: `Θ_ind` vanishes at a regular `g` none of whose `G`-conjugates
  lies in `MA`.
* `inducedCharacter_conj`: for connected real points, `Θ_ind(y g y⁻¹) = Θ_ind(g)` for all `g`
  and `y ∈ ⁰G`. Regularity and the sets of representatives are the same for `g` and `y g y⁻¹`,
  and `|D_G|` is invariant under conjugation (`weylDiscriminant_conj`).

## Continuity of `χ`

`continuous_splitCharacter_of_nontrivial`: suppose `A_G` acts on a nonzero Hilbert
representation `π` by `π(a) = χ(a)⁻¹`. Take `x ≠ 0`. Then
`χ(a)⁻¹ = ⟨x, π(a) x⟩ / ⟨x, x⟩`, which is continuous in `a` since the action is continuous, and
so is its inverse `χ(a)`. In the main proof, `δ` is irreducible (basic data), so its space is
nonzero. The first statement then makes the space of `π_{δ,ν}` nonzero, so `χ` is continuous.

## Equality almost everywhere on `⁰G`

Let `χ` be continuous. The manifold structure of `⁰G` is that of the exponential charts of
`R.zeroReductive`.

* `ofReal_mem_testFunction_zeroReductive`: a smooth compactly supported real function on `⁰G`
  is a test function of `R.zeroReductive` for the trivial character, because the split
  component of `R.zeroReductive` is trivial.
* `locallyIntegrable_of_integrable_testFunction`: if `f Ψ` is integrable for every test
  function `f ∈ C_c^∞(G, χ)`, then `Ψ` is locally integrable. At each point there is a smooth
  bump function equal to `1` near the point. Its extension to `G` lies in `C_c^∞(G, χ)`
  (`extendTestFunction_mem_testFunction`, `extendTestFunction_restrict`, module
  `ZeroGroupTestFunction`). So `Ψ` is integrable on a neighbourhood of the point.
* `ae_eq_of_hasTraceOn`: suppose `Θ`, `Θ'` on `⁰G` are such that for every
  `f ∈ C_c^∞(G, χ)` the functions `f Θ`, `f Θ'` are integrable and `π` has the traces `∫ f Θ`
  and `∫ f Θ'` at `f`. Then `Θ = Θ'` almost everywhere. Both functions are locally integrable
  by the previous item. For a smooth compactly supported real function `b` on `⁰G`, the
  extension of `b` is a test function. The two traces at it agree (`hasTraceUnique`), so
  `∫ b Θ = ∫ b Θ'`. Mathlib's `ae_eq_of_integral_contMDiff_smul_eq` concludes on the manifold
  `⁰G`.

In the main proof this is applied to the regular character `Θ` of `π_{δ,ν}` and to `Θ_ind`.
The second statement supplies the integrability and the trace for `Θ_ind`. The result is
`Θ = Θ_ind` almost everywhere on `⁰G`.

## Passage to a Cartan subgroup

* `measure_pos_of_isCompatible`: let `H` be a subgroup of a topological group `Γ` with second
  countable quotient `H\Γ`. Let `ν` be a measure on `H\Γ` compatible with a measure of `Γ` and
  a right-invariant measure of `H` (`IsCompatible`). Then `ν` is positive on nonempty open
  sets. A compatible `ν` is invariant under right translations, which act transitively. If an
  open set `W` had measure zero, so would its translates, and countably many of them cover
  `H\Γ`. Then `ν = 0`, but a compatible measure is nonzero.
* `ae_cartanSubgroup_of_ae_eq`: let `R` have connected real points, `H` be the Cartan subgroup
  of a θ-stable Cartan subalgebra and `μ_H` a Haar measure of `H`. Let `Θ` be continuous on the
  regular set of `⁰G` and `Θ'` invariant under conjugation by `⁰G`, with `Θ = Θ'`
  `μ`-almost everywhere. Then `Θ(h) = Θ'(h)` for `μ_H`-almost every regular `h ∈ H`. The proof
  has four steps.
  1. `⁰G` is unimodular (`isMulRightInvariant_zeroGroup_haar`), and so is the abelian `H`
     (`commute_of_mem_cartanSubgroup`). So a compatible measure `ν` on `H\⁰G` exists
     (`QuotientIntegration.compatibleMeasureExists`).
  2. Let `N` be a measurable `μ`-null set containing `{Θ ≠ Θ'}`. The conjugation map
     `ψ(H x, h) = x⁻¹ h x` carries `ν × |D_G| μ_H` to a multiple of `μ` restricted to a set
     (`map_cartanConjOrbit_eq_smul`). So `ψ⁻¹(N)` is null for the product measure. By Fubini
     (`Measure.ae_ae_comm`) and `ae_withDensity_iff`, for `μ_H`-almost every `h` with
     `D_G(h) ≠ 0` (that is, regular `h`) the set `{q : ψ(q, h) ∈ N}` is `ν`-null.
  3. Suppose such an `h` had `Θ(h) ≠ Θ'(h)`. `Θ` is continuous at the regular point `h`, and
     `Θ'(x⁻¹ h x) = Θ'(h)`. So `Θ(x⁻¹ h x) ≠ Θ'(x⁻¹ h x)` for all `x` in an open neighbourhood
     `V` of `1` (`isOpen_regularZeroGroup`, `cartanConjOrbit_mk`).
  4. The image of `V` in `H\⁰G` is open, since the quotient map is open, and nonempty. So it has
     positive `ν`-measure by the first item. But it lies in `{q : ψ(q, h) ∈ N}`. This is a
     contradiction.

## The main proof

`inducedCartanCharacterReduction` combines these steps. The first statement makes `χ`
continuous. The second statement and `ae_eq_of_hasTraceOn` give `Θ = Θ_ind` almost everywhere
on `⁰G`.

* Part (a) of the statement follows from this and `inducedCharacter_eq_zero`.
* For part (b), the fourth statement makes the terms invariant under conjugation by `MA`. Then
  `Θ_ind` is invariant under conjugation by `⁰G` (`inducedCharacter_conj`). The regular
  character `Θ` is continuous on the regular set. So `ae_cartanSubgroup_of_ae_eq` gives
  `Θ = Θ_ind` at almost every regular `h` of the Cartan subgroup. At such an `h`, the third
  statement provides a set of representatives. For every set of representatives `s`,
  `|D_G(h)|^{1/2} Θ(h) = |D_G(h)|^{1/2} Θ_ind(h) = Σ_{x ∈ s} F(x)` by `inducedCharacter_eq`,
  since `D_G(h) ≠ 0`.

The hypothesis of part (b) that the Cartan subgroup lies in `MA` is not used. The argument gives
the formula at almost every regular point of every θ-stable Cartan subgroup. For a Cartan
subgroup no regular point of which is `⁰G`-conjugate into `MA`, the formula says that `Θ`
vanishes almost everywhere on it.

## Relation to the literature

The implication is the passage from the distribution identity to the values of the character on
the Cartan subgroups. Knapp 1986, §X.3, printed pp. 352–354, makes this passage in the remarks
after (10.27) and in Proposition 10.21. There the character is identified with a locally
integrable function given on each Cartan subgroup. Here the identification goes through
almost-everywhere uniqueness of densities on the manifold `⁰G` and the Weyl-type pushforward
`map_cartanConjOrbit_eq_smul`. The values on each Cartan subgroup come from the continuity of
the regular character on the regular set.

## Sources

- A. W. Knapp, *Representation Theory of Semisimple Groups: An Overview Based on Examples*,
  Princeton University Press, 1986: §X.3, printed pp. 352–354 ((10.27), Proposition 10.19 and
  Proposition 10.21).
