# Proof of Corollary 8.2 of the stable trace formula

`unramifiedGroupCorollary` proves `UnramifiedGroupCorollaryStatement`,
the formulation of Corollary 8.2 in `UnramifiedGroupTransfer`. It pairs the
group case of Proposition 8.1 with the transfer calculation on stable basis
elements. The first part uses `UnramifiedLeviTransferProof`. See J. Arthur,
*A stable trace formula I. General expansions* (2002), §8, pp. 107–108.

The preprint `arthur-stable-trace-formula-I` has SHA-256
`16d531cfb5fec53364b51b35fa2fa63b333d768f393af9b486393261179b17cb`.

## Proposition 8.1 for `M = G`

`unramifiedGroupTransfer` proves `UnramifiedGroupTransferStatement`. By
`UnramifiedLeviSystem.transferred_eq_endoscopic` (part 4 of Proposition 8.1, from the local
model), `r^G(ℓ)` is the endoscopic expression `Σ_{G' ∈ 𝓔_{G'}(G)} ι_{G'}(G, G') s^{G̃'}(ℓ')`.
Since `e₀` is the only element, `Fintype.sum_eq_single` reduces the sum to the term `e₀`, whose
coefficient is `1`. It remains to evaluate `s^{G̃'}(ℓ')`, and the target pair is quasisplit
(`target_quasiSplit`).

- If `V ⊇ V_ram(G̃')`, the lemma `stableFunction_eq` gives
  `s^{G̃'}(ℓ') = r^{G̃'}(ℓ') - Σ_{𝓔⁰} …`. The set `𝓔⁰_{G̃'}(G̃')` of elements other than `self`
  is empty by hypothesis, so the sum is `0` (`Fintype.sum_empty`).
- Otherwise `stableFunction_eq_zero` gives `s^{G̃'}(ℓ') = 0`.

## The identity (8.3)

`unramifiedTransferMatching` proves `UnramifiedTransferMatchingStatement` one element
`d ∈ DS'.Δ` at a time, by the coverage hypothesis.

- If both sides of (8.3) have value `0` at `d`, the claim holds: when `unram` fails the left side
  is the value at the test `0`, which is `0` because the linear form is additive (`map_zero`).
- Otherwise `d = productE d' ℓ'` with `d' ∈ DV'.Δ` and `ℓ' ∈ L(G̃'^V_S)`. The product law rewrites
  `imageS d` as the image of `imageV d'` under `d ↦ productE d (ell ℓ')`. By `productE_apply`, the
  value of a product test at a product element is the product of the values,
  `(f ⊗ g)^E(productE d ℓ) = f^E(d) · σ^V_S(ℓ)(g)`.
  - If `imageV d'` is `none`, then `f'^E(d') = 0` by the transfer hypothesis on `V`, and the left
    side is `0 · σ(ℓ')(u') = 0` (or the value at the test `0`); the right side is `0`.
  - If `imageV d' = some e`, the right side is `f^E(e) · σ(ell ℓ')(u)` and the left side is
    `f'^E(d') · σ(ℓ')(u')` if `unram` holds and the value at `0` otherwise. The transfer
    hypothesis on `V` gives `f'^E(d') = f^E(e)`, and (8.2) for `M = G` gives
    `σ(ell ℓ')(u) = σ(ℓ')(u')` if `unram` holds and `0` otherwise.

## The corollary

`unramifiedGroupCorollary` is the pair `⟨unramifiedGroupTransfer, unramifiedTransferMatching⟩`.
