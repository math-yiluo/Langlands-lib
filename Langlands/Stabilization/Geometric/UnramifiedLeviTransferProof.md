# Proof of Proposition 8.1 of the stable trace formula

Module `Langlands.Stabilization.Geometric.UnramifiedLeviTransferProof`. The theorem
`unramifiedLeviTransfer` proves `UnramifiedLeviTransferStatement`, Proposition 8.1 of J. Arthur,
*A stable trace formula I. General expansions*, Doc. Math. 7 (2002), §8, pp. 104–107, in the form
of the module `Langlands.Stabilization.Geometric.UnramifiedLeviTransfer`. Part 4 uses the theorem
`unramifiedLeviReduction` of the module
`Langlands.Stabilization.Geometric.UnramifiedLeviSplittingProof`, which proves the reduction of
(8.2) to one place.

## The lemmas

All lemmas are in the namespace `UnramifiedLeviSystem`, for a fixed `X : UnramifiedLeviSystem`.

- `stableFunction_eq_zero` (part 1): unfolding `stableFunction`, the condition "`G` quasisplit and
  `V ⊇ V_ram(G)`" fails, so the value is `0`.
- `stableFunction_eq`: for quasisplit `G` with `V ⊇ V_ram(G)`, unfolding gives the defining
  recursion `s^G_M(ℓ) = r^G_M(ℓ) - Σ_{G' ∈ 𝓔⁰_M(G)} ι_M(G, G') s^{G̃'}_M(ℓ)`.
- `transferred_trivial` (part 2): split the sum over `𝓔_M(G)` in the endoscopic expression into the
  term `G' = G` and the sum over the other elements (`Fintype.sum_eq_add_sum_subtype_ne`). By
  `coeff_self` and `self_eval` the first term is `s^G_M(ℓ)`. Substituting `stableFunction_eq`,
  the two sums over `𝓔⁰_M(G)` cancel and leave `r^G_M(ℓ)`.
- `eq_stableFunction` (part 3): strong induction on `dimension`. Let `s` vanish when
  `V ⊉ V_ram(G)` and satisfy (8.2) for `M' = M`. Fix a quasisplit pair. If `V ⊉ V_ram(G)`, both
  functions vanish. Otherwise split off the term `G' = G` in the hypothesis as in part 2, which
  gives `r^G_M(ℓ) = s(G, M)(ℓ) + Σ_{G' ∈ 𝓔⁰_M(G)} ι_M(G, G') s(G̃', M̃')(ℓ)`. Each `G̃'` here is
  quasisplit (`target_quasiSplit`) of smaller dimension (`dimension_lt`), so by induction `s`
  equals `stableFunction` there. Comparison with `stableFunction_eq` gives `s = s^G_M` at `(G, M)`.
- `transferred_eq_endoscopic` (part 4): write `ℓ'` as `toDatum ℓ₀` by surjectivity. By
  `transferred_eq` and `endoscopic_eq`, the claim is the identity (8.2) of the local model for its
  ambient group `top` on the nonempty set `places`. The first part of `unramifiedLeviReduction`
  gives the identity at each single place from the local inputs. The second part, with the two
  splitting formulas, extends it to `places`.
- `endoscopicExpression_eq_zero` (part 5): if `M'` ramifies at a place of `S ∖ V`, then
  `target_ramified` says that no target `G̃'` has `V ⊇ V_ram(G̃')`. So each `s^{G̃'}_{M̃'}`
  vanishes by part 1, and so does the sum.

`unramifiedLeviTransfer` assembles the five parts.
