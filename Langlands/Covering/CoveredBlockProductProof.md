# Takeda's ordered block product

`Langlands.Covering.GenuineAutomorphic.coveredBlockProduct_mul_surjective` proves
`CoveredBlockProductStatement` from `Langlands.Covering.GlobalMetaplecticTensorProductStatements`.
Under `HasPowerBlockCommutation p B n`, the ordered product of the subgroups `H_i` is
multiplicative. It is surjective onto `H` when the rank `r` is positive and the projection
`p : E →* AdelicGL K r` is surjective.

## Proof

Each `H_i` is the join of the image of the rational block lift and the determinant-power
subgroup. For distinct blocks, `HasPowerBlockCommutation` gives commutation whenever one of
the elements belongs to the determinant-power subgroup. Two elements from the rational images
commute because their single-block embeddings commute in the rational Levi and `s` is a
homomorphism. The proof uses the preimage of a singleton centralizer to extend commutation
from the two generating subgroups to their join, in each argument.

`MonoidHom.noncommPiCoprod` combines the resulting commuting block inclusions into a
homomorphism to `coveredLevi p B`. Enumerating its finite product by `List.finRange` identifies
it with the `List.ofFn` product of `coveredBlockProduct` after inclusion into the covered Levi.
Injectivity of this inclusion gives multiplicativity in `H`.

For surjectivity, the range is a subgroup of the covered Levi, so it suffices to show that it
contains the rational lift and the determinant-power subgroup of the Levi. The rational lift
factors into the lifts of the single blocks using `B.leviEquiv K` and the identity that the
product of all single-coordinate tuples reconstructs the original tuple.

For an element `x` of the Levi determinant-power subgroup, surjectivity of `p` gives a lift
of each embedded block coordinate. The lifted blocks have the same determinants as their
respective coordinates, so they belong to the block determinant-power subgroups. The product
`y` of these lifts has the same block coordinates as `x`. The element `x * y⁻¹` therefore has
identity coordinates. It belongs to the determinant-power subgroup of the block containing
the first matrix coordinate, which exists because `0 < r`. A tuple supported on this block puts
`x * y⁻¹` in the range. Multiplying it by `y` puts `x` in the range.

## Sources

The proof uses the block product of Takeda's (3.10) and (5.1) in the general group setting of
`CoveredBlockProductStatement`. It uses the given block commutation and rational lift to verify
the generator relations, and uses the projection kernel through the identity-coordinate
calculation.

- S. Takeda, *Remarks on metaplectic tensor products for covers of GL_r*, Pacific J. Math. 290
  (2017), 199–230, (3.10), p. 213 (PDF p. 16). Registered source
  `takeda-2017-remarks-metaplectic-tensor-products`, SHA-256
  `c341bcdeca3f89f6a18fe2641ce9dc81e9fa8961e8422a41909a2b006948a246`.
  [DOI 10.2140/pjm.2017.290.199](https://doi.org/10.2140/pjm.2017.290.199)
- S. Takeda, *Metaplectic tensor products for automorphic representations of GL̃(r)*,
  Canad. J. Math. 68 (2016), 179–240, Lemmas 3.1–3.2, p. 194 (PDF p. 16), and (5.1),
  p. 215 (PDF p. 37). Registered source
  `takeda-2016-metaplectic-tensor-products-automorphic-gl`, SHA-256
  `59cd06c7d2136ebc1bae715cfaaed1522f7f27b69c105f07c22b77ab045d0372`.
  [DOI 10.4153/CJM-2014-046-2](https://doi.org/10.4153/CJM-2014-046-2)

`ordered_prod_mulSingle` recovers a tuple in a finite dependent product of monoids by multiplying its single-coordinate tuples in index order.
