# Weak equivalence in the block factors of a normalized product

Kaplan, Lapid and Zou call two genuine irreducible representations weakly equivalent
when one is a twist of the other by `χ ∘ det` for a character `χ` of `Fˣ` with
`χ ^ n = 1` (Definition 4.2, printed p. 1063). After Remark 4.9 (printed p. 1066) the
paper deduces from Proposition 3.19 and Remark 4.4 (printed p. 1064) that the
metaplectic tensor product induces a bijection between tuples of weak classes of the
blocks and weak classes of the covered Levi subgroup; Remark 4.9 itself says that two
central characters agreeing on the small centre `Z_{r,sml}` differ by a character of
`G_r / H_r`, and twisting by it matches the corresponding representations. This module records the
consequence for normalized parabolic induction: on a fixed block shape, positionwise
weakly equivalent irreducible factors give weakly equivalent normalized products, and
isomorphic ones when the ambient central characters agree.
[doi:10.1090/ert/659](https://doi.org/10.1090/ert/659)

## Setting

`B` is a block shape of `r` with at least one block, `σ` is the Kazhdan–Patterson cocycle
`(K r).pointwiseMul (determinantTwist H c)` of rank `r` with the topology of `D r`, and
the block covers carry the cocycles `(K (B.size i)).pointwiseMul (determinantTwist H c)`
with the topologies of `D (B.size i)`. The theorems assume that `0 < r`, that every
cocycle in the family has the Kazhdan–Patterson torus law `torusPairing H c` on
diagonal matrices, that `H` is skew-symmetric, and that `H a` is trivial exactly when
`a` is an `n`-th power. The tensor predicate is
`IsGenuineMetaplecticTensorProduct` for a comparison cochain `m` between the block
cocycle and `σ` on the Levi subgroup, and the product is `kpNormalizedInduction σ (D r)`.

## Declarations

- `KPBlockwiseWeaklyEquivalent hn K H c D ε B π π'`: for every block `i`, the genuine
  representations `π i` and `π' i` of the `i`-th block cover are weakly equivalent
  (`IsKPWeaklyEquivalent`).

- `kpInduced_iso_of_weakBlockEquivalence`: if `π` and `π'` are blockwise weakly
  equivalent, every `π' i` is irreducible, `τ` is a metaplectic tensor product of `π` at
  the ambient central character `ω` for a comparison `m`, and `τ'` is one of `π'` at the
  same `ω` for a comparison `m'`, then the normalized products of `τ` and `τ'` are
  isomorphic.

- `kpInduced_weaklyEquivalent_of_weakBlockEquivalence`: under the same hypotheses, with
  `τ` realized at `ω` and `τ'` at a possibly different ambient central character `ω'`,
  the normalized products of `τ` and `τ'` are weakly equivalent.

## Proof

Blockwise weak equivalence keeps the tensor predicate for the same Levi representation
and the same `ω` (`IsGenuineMetaplecticTensorProduct.of_block_weakEquivalences`): a
twist by `χ ∘ det` with `χ ^ n = 1` is trivial on the determinant-power subgroup of each
block, so the restricted block tensors are isomorphic. The predicate does not depend on
the comparison cochain (`isGenuineMetaplecticTensorProduct_iff_of_comparison`). So `τ`
is a tensor product of `π'` at `ω` for `m'`. If `ω' = ω`, uniqueness of the tensor
product at a fixed character (`nonempty_iso_of_isGenuineMetaplecticTensorProduct`) gives
`τ ≅ τ'`, and induction carries the isomorphism.

For different characters, the restricted block tensor of the irreducible family `π'` is
nonzero (`coveredLeviBlockPowerTensor_nontrivial`), and `ω` and `ω'` both describe the
action of the centre on it (`centralCharacterCompatible_of_isGenuineMetaplecticTensorProduct`),
so they agree on every element of the ambient centre whose underlying element lies in the
determinant-power Levi preimage, that is, on the intersection of the ambient centre with
that preimage. By
`exists_kpDeterminantTwist_of_smallCenter_agreement`, `ω'` is the twist of `ω` by
`χ ∘ det` for some `χ` with `χ ^ n = 1`. The determinant twist of the product of `τ` is
the product of a tensor product of `π'` at the twisted character
(`kpDeterminantTwist_induced_product`), which is isomorphic to `τ'` by uniqueness. This
gives the twist required by `IsKPWeaklyEquivalent`.
