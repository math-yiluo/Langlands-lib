# Nonvanishing of root brackets on a split chart

Module `Langlands.Endoscopy.Weighted.FacetSplitBracketNonzero`.

The module proves `Langlands.Endoscopy.Weighted.Facet.SplitBracketNonzeroStatement`
(module `Langlands.Endoscopy.Weighted.FacetSplitBracketNonzeroStatement`) as
`splitBracketNonzero`, through the theorem

`SplitChart.raw_lie_ne_zero (S : SplitChart R k) (hp : 5 ≤ ringChar k) (htoral : …)
  (h : D.datum.root d = D.datum.root a + D.datum.root b) : ⁅S.raw a, S.raw b⁆ ≠ 0`,

whose hypotheses are those of the statement. The bracket is the one of
`Langlands.GroupScheme.Lie.FieldLie` on the Lie algebra of the base change of `S.G` to the
algebraic closure `kbar` of `k`. The module has four auxiliary results.

## `string_lie_lie`: an `𝔰𝔩₂` string computation

Let `L` be a Lie algebra over a field `K` and `W : ℤ → Submodule K L` a family of subspaces
with elements `e, f ∈ L`, scalars `κ, P ∈ K` and `q ∈ ℕ` such that

- `⁅e, W n⁆ ⊆ W (n + 1)` and `⁅f, W n⁆ ⊆ W (n - 1)`;
- `⁅⁅e, f⁆, w⁆ = κ (P + 2n) w` for `w ∈ W n`;
- for `0 ≤ n ≤ q`, the space `W n` is spanned by one nonzero vector;
- `W (q + 1) = 0`.

Then for `0 ≤ m ≤ q` and `w ∈ W m`,

`⁅f, ⁅e, w⁆⁆ = κ (q - m) (P + q + m + 1) w`.

The proof is a downward induction on `m`. For `m = q` the vector `⁅e, w⁆` lies in
`W (q + 1) = 0`. For `m < q` write `W m = K x` and `W (m + 1) = K y` with `y ≠ 0`, so that
`⁅e, x⁆ = α y` and `⁅f, y⁆ = β x`. The Jacobi identity `lie_lie` on `y`, together with the
induction hypothesis for `y ∈ W (m + 1)`, gives

`κ (P + 2(m + 1)) y = βα y - κ (q - m - 1) (P + q + m + 2) y`.

Since `y ≠ 0`, `αβ = κ (q - m) (P + q + m + 1)`; and `⁅f, ⁅e, t x⁆⁆ = t αβ x`.

## `lie_lie_toral`

For a split pinning `p` of a group `G` over a field `K`, if `⁅e, f⁆ = κ • toralVector p ξ`
and `w` lies in the weight space of `α`, then
`⁅⁅e, f⁆, w⁆ = κ · (characterValue α ξ).snd • w`. This is `PinnedOrbit.toral_bracket`
(module `Langlands.Endoscopy.Weighted.PinnedRoots`) after pulling out the scalar.

## `SplitPinning.lie_ne_zero`: the pinned form

Let `p` be a split pinning of `G` over a field `K` in which `1, 2, 3, 4` do not vanish, with
root datum `Φ = p.rootDatum`. Let `X c` be nonzero vectors in the root spaces of the roots
`c` of `Φ`. Let `i, j` be roots such that `i + j` is a root. Suppose that
`⁅X_i, X_{-i}⁆ = κ • toralVector p ξ` with `κ ≠ 0`, where `-i = Φ.reflectionPerm i i`. Suppose
also that the tangent character values of `ξ` are the pairings with the coroot of `i`:
`(characterValue ψ ξ).snd = ⟨ψ, i^∨⟩` for every character `ψ`. Then `⁅X_i, X_j⁆ ≠ 0`.

The proof applies `string_lie_lie` with `e = X_i`, `f = X_{-i}`, `P = ⟨j, i^∨⟩`, `q` the
top coefficient `Φ.chainTopCoeff i j` of the `i`-string through `j`, and `W n` the weight
space of `j + n i`.

- Mathlib's root-string lemmas (`Mathlib.LinearAlgebra.RootSystem.Chain`) apply, since the
  root datum of a split pinning is reduced (`p.isReduced`). Since `i + j` is a root, the
  roots `i, j` are linearly independent (`linearIndependent_of_add_mem_range_root'`) and
  `q ≥ 1` (`one_le_chainTopCoeff_of_root_add_mem`). With the bottom coefficient
  `r = Φ.chainBotCoeff i j`, the string is `{j + n i : -r ≤ n ≤ q}`
  (`root_add_zsmul_mem_range_iff`), `r - q = ⟨j, i^∨⟩` (`chainBotCoeff_sub_chainTopCoeff`)
  and `r + q ≤ 3` (`chainBotCoeff_add_chainTopCoeff_le_three`).
- Raising and lowering: `Lie.lie_mem_weightSpace_add` (module
  `Langlands.GroupScheme.Lie.WeightSpaceBracket`), with `X_{-i}` in the weight space of `-i`.
- The action of `⁅X_i, X_{-i}⁆` on `W n`: `lie_lie_toral` and the hypothesis on `ξ`, with
  `⟨j + n i, i^∨⟩ = ⟨j, i^∨⟩ + 2n`.
- For `0 ≤ n ≤ q`, `j + n i` is a root `c`, and its weight space is the line spanned by `X c`.
  The line comes from `SplitKillingForm.finrank_weightSpace_root` (module
  `Langlands.GroupScheme.Reductive.SplitKillingForm`) and `finrank_eq_one_iff_of_nonzero'`.
- `W (q + 1) = 0`: the character `j + (q + 1) i` is not a root, and it is nonzero by linear
  independence. The roots of `Φ` are exactly the nonzero characters with nonzero weight
  space (`p.isRootDatum`).

At `m = 0`, `w = X_j`, the string computation gives
`⁅X_{-i}, ⁅X_i, X_j⁆⁆ = κ q (⟨j, i^∨⟩ + q + 1) X_j = κ q (r + 1) X_j`. If `⁅X_i, X_j⁆ = 0`,
then `κ q (r + 1) = 0` since `X_j ≠ 0`. But `κ ≠ 0`, and `q (r + 1)` is one of `1, 2, 3, 4`
because `q ≥ 1` and `q + r ≤ 3`, so it does not vanish in `K`.

## The chart

`natCast_ne_zero_of_lt_five` shows that `1, …, 4` do not vanish in `kbar` when
`5 ≤ ringChar k`: if `n` vanishes in `kbar` it vanishes in `k`, so `ringChar k` divides `n`
(`ringChar.spec`).

`SplitChart.raw_lie_ne_zero` applies `SplitPinning.lie_ne_zero` to the split pinning
`S.p.toSplitPinning`, with `X c = S.raw (S.L.index c)` and `i, j` the indices of `a, b` under
the Levi coordinates `S.L`.

- `X c` lies in the root space of `c` by `S.mem` and `S.L.root`, and it is nonzero by
  `S.nonzero`. The sum of the roots of `i` and `j` is the root of the index of `d`, by `h`.
- The opposite index `Φ.reflectionPerm i i` corresponds to an element of `R` whose root is
  `-a` in `D.X`, since `S.L.weight` is injective. The hypothesis `htoral` for `a` and this
  element gives `κ`.
- `S.toral` writes the toral vector of the coordinates `χ ↦ ⟨χ, a^∨⟩` as
  `toralVector S.p.toSplitPinning ξ` with `IsToralTangent ξ (S.L.coordinates X)`. By
  `LeviCoordinates.coordinates_apply` and `LeviCoordinates.pairing`, the tangent character
  values of `ξ` are `⟨ψ, i^∨⟩`.

Finally, `splitBracketNonzero` introduces the binders of the statement and applies
`SplitChart.raw_lie_ne_zero`.

The pinned form is stated for an arbitrary group over a field so that its weight-space
arguments do not unfold the base change of `S.G`.

## Origin

The result is the nonvanishing of the structure constants `N_{a,b} = ±(r + 1)` of Chevalley's
theorem (J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, GTM 9,
§25.2) in characteristic at least `5`, needed for the comparison in J. Fintzen, *On the
Moy–Prasad filtration*, J. Eur. Math. Soc. 23 (2021), Theorem 4.1.1. The proof here uses no
Chevalley basis. It obtains the factor `q (r + 1)` from the `𝔰𝔩₂` action along the root
string.
