# Commuting a factor past a normalized product

This module is bookkeeping for normalized products of smooth representations of general
linear groups. It works up to the rank transports absorbed by `CastIso` (module
`MoeglinWaldspurgerCastCalculus`). It rewrites products over arbitrary block shapes as binary
products. It also shows that a representation commuting with every block of a product
commutes with the product.

## Products as binary products

* `castIso_product_single`: a product over a one-block shape is its block
  (`singleBlockNormalizedProductEquiv` and the rank transport `rankCastEquiv`).
* `castIso_product_head`: a product over a shape with at least two blocks is the binary product
  of its first block and the product of the other blocks (`TadicBlockRing.nonempty_iso_binary`,
  that is, induction in stages along the first block).
* `castIso_product_two`, `castIso_product_three`: products of exactly two or three blocks are
  their binary products, right-nested in the three-block case.
* `castIso_twist_cast`, `castIso_twist_cast'`: twisting by `|det|^z` commutes with the literal
  rank transport `h ▸ A`. The primed form allows a proved equality of the twisting parameters.

## Commutation

`Commutes T Z R` means `Z × R ≅ R × Z` up to rank transport.

* `Commutes.of_castIso`: commutation passes to `CastIso`-related second factors.
* `Commutes.binary`: if `Z` commutes with `R₁` and with `R₂` (all of positive rank), then `Z`
  commutes with `R₁ × R₂`. The chain is
  `Z × (R₁ × R₂) ≅ (Z × R₁) × R₂ ≅ (R₁ × Z) × R₂ ≅ R₁ × (Z × R₂) ≅ R₁ × (R₂ × Z) ≅ (R₁ × R₂) × Z`,
  using associativity of binary products (`castIso_assoc`).
* `Commutes.product`: if `Z` has positive rank and commutes with every block of a normalized
  product, it commutes with the product. The proof is by induction on the number of blocks,
  splitting off the first block with `castIso_product_head`.
