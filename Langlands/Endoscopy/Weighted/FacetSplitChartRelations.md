# Common structure constants of charts normalized by the same words

Module `Langlands.Endoscopy.Weighted.FacetSplitChartRelations`.

Let `C : Chart R P` be a chart over the separable closure `K` of the local field `F` and
`S' : SplitChart R k` a split chart over the algebraic closure `k̄` of the residue field, both
normalized by the same words `w` (`NormalizedBy`, modules
`Langlands.Endoscopy.Weighted.FacetNormalization` and
`Langlands.Endoscopy.Weighted.FacetSplitChart`: each is the restriction of an ambient chart
built from the words). Under the Waldspurger bound the module proves:

- for a root triple `α_d = α_a + α_c` one integer `n` gives `⁅X_a, X_c⁆ = n • X_d` in both
  charts;
- for opposite roots `α_c = -α_a` one integer `n`, nonzero in `K` and in `k̄`, gives
  `⁅X_a, X_c⁆ = n • H_a` in both, with `H_a` the toral vector with coordinates
  `χ ↦ ⟨χ, a^∨⟩`;

and, on the chart side, turns these relations into relations between the residues of the
transport data realized by `C`: `n r_d = r_a r_b n'` for root triples and `n = r_a r_b n'`
for opposite roots, where `n'` is the integer of the transported roots and `r_a` is the
residue `t.residue τ a`. These residue equations are derived here; they are the means by
which the Library implements, for the linear part of every tame operator, a comparison
analogous to the one in the proof of Fintzen, *On the Moy–Prasad filtration* (JEMS 23, 2021),
Theorem 4.1.1, pp. 4048–4050. The local group `G` in that theorem is defined over a maximal
unramified extension `K` of the local field. On p. 4050 the automorphism `h` of the split
model over `ℤ̄[1/e]` (with `ℤ̄` the integral closure of `ℤ` in an algebraic closure of `ℚ`)
preserves its torus and rescales its root parametrizations by constants `C_α`. The source
does not state the residue equations above.

## Restriction of charts

- `insertRoots_single`, `insertRoots_zero` (private): extending root coordinates by zero from
  `S ⊆ R` sends the indicator of `a` to the indicator of `a` and `0` to `0`.
- `Chart.expand_single_one`, `SplitChart.expand_single_one`: the coordinates `(0, 1_a)` expand
  to the root vector of `a`; `Chart.root_ne_zero`: root vectors are nonzero.
- `Chart.Restricts.injective`, `Chart.Restricts.map_root` (private),
  `Chart.Restricts.map_toral`, `Chart.Restricts.lie_root` and the same for
  `SplitChart.Restricts` (all public there): the Lie map of a restriction is injective (the
  coordinates of the ambient chart determine those of the restricted one), sends root vectors
  and toral vectors to the ambient ones, and so a bracket relation between ambient root
  vectors restricts.
- The three private lemmas are kept local to this module because the module
  `Langlands.Endoscopy.Weighted.FacetSubsystemTransportProof` declares public lemmas with the
  same names stating the same facts (there `insertRoots_single` uses classical decidable
  equality, here explicit `DecidableEq` instances).

## The Waldspurger bound

- `not_dvd_two_of_good`: when there is a root, `WaldspurgerGood N p` with
  `finrank ℤ D.X ≤ N` gives `p ≥ 3`, so `p ∤ 2`; hence `two_ne_zero_sep` (`2 ≠ 0` in `K`) and
  `two_ne_zero_bar` (`2 ≠ 0` in `k̄`).
- `exists_ne_zero_one_add`: if `2 ≠ 0`, then `y = 1` has `y ≠ 0` and `1 + y ≠ 0`.
- `weyl_isUnit_of_good_bar`: the order of the Weyl group of a pinning with Levi coordinates
  over `k̄` is invertible in `k̄` (it divides the order of the Weyl group of the datum, which
  `p` does not divide by `not_dvd_card_of_lattice`); the companion over `K` is the Library
  lemma `weyl_isUnit_of_good`.

## Common integers

- `Chart.FromWords.exists_bracket`, `Chart.FromWords.exists_bracket_opposite`: for an
  ambient chart `M` and an ambient split chart `M'` built from the same words, the two
  statements above, from `exists_bracket_words` and `exists_bracket_words_opposite` (module
  `Langlands.Endoscopy.Weighted.FacetSplitChartBracket`) applied to the pinned groups of `M`
  over `K` and of `M'` over `k̄`.
- `exists_bracket_normalized`, `exists_bracket_normalized_opposite`: the same for `C` and `S'`
  normalized by `w`, by restriction from the ambient charts.

## Residue relations on the chart side

For `C` realizing the transport data `t` (`C.Realizes t`) at a position `v`
(`t.Position v`) and a tame operator `τ`:

- `Transport.Position.shift_add`, `Transport.Position.shift_neg`: the shifts of the transport
  data are additive on root triples and opposite on opposite roots.
- `Chart.Realizes.residue_triple`: if `⁅X_a, X_b⁆ = n X_d` and
  `⁅X_{ι a}, X_{ι b}⁆ = n' X_{ι d}` (with `ι = t.index τ`), then `n r_d = r_a r_b n'` in `k̄`.
  Proof: choose a Galois element `σ` realizing `τ` (`exists_realizedBy`); by
  `Chart.Realizes.multiplier` it sends `X_a` to `c_a X_{ι a}` with `c_a` in the graded piece
  of the shift of `a` and reducing to `r_a`. Applying `σ` to the bracket relation gives
  `n c_d = c_a c_b n'` in the tame field; this is an identity in the graded piece of the
  shift of `d`, and reduction (`LiftGrade.reduce_mul`) gives the claim.
- `Chart.Realizes.changePoint_toralCoroot`, `Chart.expand_toralCoroot_ne_zero`: the Galois
  action moves the coordinate vector of the coroot of `a` to that of `ι a` (by
  `Chart.Realizes.coroot`, module `Langlands.Endoscopy.Weighted.FacetChartCoroots`), and
  `H_a ≠ 0` when `2 ≠ 0`.
- `Chart.Realizes.residue_opposite`: if `⁅X_a, X_b⁆ = n H_a` and
  `⁅X_{ι a}, X_{ι b}⁆ = n' H_{ι a}` for opposite roots, then `n = r_a r_b n'` in `k̄`, by the
  same argument in the graded piece of depth `0`, using `Chart.Realizes.tangent` for the
  action on toral vectors.
