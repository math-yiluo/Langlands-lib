# Levi decomposition of rational points of a parabolic

Here `l : M → P`, `iU : U → P` and `p : P → G` are homomorphisms of group schemes over a number field
`F`, and the hypothesis of both statements is that the multiplication morphism
`subgroupMultiplication l iU : M × U → P` is an isomorphism of schemes. No hypothesis is made on `p`.

- `exists_rational_levi_mul_radical`: for every rational point `γ` of `P` there are rational points
  `m` of `M` and `u` of `U` such that, in `G(𝔸)`, the image under `p` of the principal adele of `γ`
  is the product of the image under `l ≫ p` of the principal adele of `m` and the image under
  `iU ≫ p` of the principal adele of `u`. The conclusion is this equality of images in `G(𝔸)`; the
  statement does not record the equality `γ = l(m) iU(u)` in `P(F)`, which is established only inside
  the proof.
- `exists_rationalImage_levi_mul_radical`: every element of `rationalImage F p` is a product of an
  element of `rationalImage F (l ≫ p)` and an element of `rationalImage F (iU ≫ p)`.

## Proof

For the first statement, composing the rational point `γ` with the inverse of the multiplication
isomorphism gives a point of `M × U`, whose two projections are `m` and `u`. Composing back with the
multiplication, by `comp_subgroupMultiplication`, gives `l(m) iU(u) = γ` in `P(F)`. Applying the
principal adele map and the homomorphism induced by `p`, which are multiplicative, and using the
naturality `rational_naturality` of the principal adele map for `l` and for `iU` together with the
functoriality `map_comp_apply_of_hom` of the adelic points, turns this into the stated equality in
`G(𝔸)`.

The second statement is the first applied to a rational point whose image is the given element.
