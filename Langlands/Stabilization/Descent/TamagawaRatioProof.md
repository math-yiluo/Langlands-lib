# Proof of the parameter-to-orbit ratio

`Langlands.Stabilization.Descent.tamagawaRatio` proves `TamagawaRatioStatement`.
It implements the combination in Mœglin–Waldspurger, vol. 2, VII.7.15,
p. 915, with the inverse constant of Proposition VII.7.10 on p. 900.

## The three calculations

The proof applies three Library theorems to the hypotheses of the statement.

* `tamagawaIndex` (VII.7.14) gives, in its second part, the formula
  $d(I^\star,G)=x^{-1}\tau(G)C(\tilde G)^{-1}\operatorname{covol}(L_H)^{-1}$
  for `R.d`.
* `tamagawaVolume` (VII.7.12) gives, in its third conjunct, the ratio
  $|P_0|/|\Omega|=\tau(I^\star)\tau(G)^{-1}d(I^\star,G)\prod_v|Q_v|$,
  with `R.d` as the degree and `τ` as $\tau(G)$.
* `tamagawaComparison` (VII.7.13), applied with the product `∀ v, Q v` as the
  finite group of local components, gives in its second conjunct
  $\tau(I^\star)=\tau(\bar G^\star)\,x\,[I_0:H]^{-1}[J:\ker c]\,|\prod_v Q_v|^{-1}$.

The order of the product of the local component groups in the comparison
agrees with the product of the local orders in the volume calculation by
`Nat.card_pi` and `Nat.cast_prod`.

## Transport to a representative

Fix `d`. The orbit equivalence `Ω ≃ D` identifies the two denominators by
`Nat.card_congr`, and `τ' d` is replaced by `τH`. The rational and local
indices are unchanged by the given isomorphisms `e d` and `eV d` by
`Subgroup.index_map_equiv`, after rewriting `H' d` and `K' d` as the images of
`H` and of the kernel of `c`.

The lattice equivalence `eL d` is compatible with the embeddings in `E`, so it
gives equality of the two submodules `L' d = LH`. The inclusion of `LH` in
`L' d` follows by taking the image of each vector, the reverse inclusion by
taking a preimage under the surjective map `eL d`. Thus the covolumes agree
for the same measure.

## Cancellation

Finally the private lemma `ratio_cancel` substitutes the three equations and
collects the products of $\tau(G)$, $x$ and the component order with their
inverses. The first is nonzero by hypothesis, the second because the kernel
of `r` is finite and nonempty and its image has finite index, and the third
because a finite product of finite groups is finite and nonempty. This leaves
the inverse of $C(\tilde G)$ from the formula for `R.d`, as required for the
cancellation of VII.8.1 on p. 916.
