# Rational invariance of the metaplectic tensor restriction

The theorem `Langlands.Covering.GenuineAutomorphic.metaplecticTensorRestrictionRationalInvariant`
proves `MetaplecticTensorRestrictionRationalInvariantStatement.{u, v}`. The
[statement page](GlobalMetaplecticTensorProductStatements.md) defines the
notation and the precise hypotheses. In particular, the rank is positive,
`p` is surjective, the determinant-power subgroup of each block commutes with
every other covered block, and every function in `V i` is left invariant under
the restricted rational lift of that block. For `G ∈ σ` and for `x ∈ H` with
ambient value `s γ` for `γ` in the rational Levi, the theorem gives
`G (x * h) = G h` for all `h ∈ H`.

## Proof

Write `P` for `coveredBlockProduct p B n s hs : (∀ i, H_i) → H`. The proof
uses `coveredBlockProduct_mul_surjective` for multiplicativity and
surjectivity of `P`. For a given `h ∈ H`, surjectivity gives a tuple `a` with
`P a = h`. [Ordered block product](CoveredBlockProductProof.md)

Membership of `γ` in the rational Levi expresses it as the block diagonal
embedding of its rational blocks `γBlocks`. Let `y i` be the restricted lift
of `γBlocks i`, viewed in `H_i` via the rational-lift subgroup. The identity
`Finset.noncommProd_mulSingle` recovers the tuple `γBlocks` as the product of
its tuples supported in just one coordinate. The proof writes this as an
ordered list product using `Finset.noncommProd_toFinset` and applies the
homomorphism `s.comp (B.leviEmbedding K)`. The resulting product is the
ambient value of `P y`, so `P y = x` by the ambient equality for `x` and
subtype extensionality. Multiplicativity now gives `P (y * a) = x * h`.

By `mem_metaplecticTensorRestriction`, the pullback `F = G ∘ P` lies in
`blockRestrictionTensor`. The proof applies `Submodule.span_induction` to
`F (y * a) = F a`. For a generator of the span, `F` is a product of
functions restricted from the `V i`. Each factor has the same value at
`y i * a i` and `a i` by rational invariance of its originating function on
the covered block. The equality is preserved by zero, addition and complex
scalar multiplication, giving `G (x * h) = G h`.

## Source correspondence

Takeda describes the ordered surjection (3.10) and the rational left
invariance of the descended space on p. 213 of the 2017 paper. Proposition
5.2 of the 2016 paper gives the corresponding assertion following (5.1).
Its proof rewrites evaluation after a rational Levi translation as a product
of evaluations after the rational translations in the individual blocks and
then uses the left invariance of those factors. The Lean proof uses the same
blockwise equality for the tensor generators and takes membership of the
pullback in their span from the definition of `σ`.

- S. Takeda, *Remarks on metaplectic tensor products for covers of GL_r*,
  Pacific J. Math. 290 (2017), 199–230, (3.10) and the following paragraph,
  printed p. 213 (PDF p. 16). Registered source
  `takeda-2017-remarks-metaplectic-tensor-products`, SHA-256
  `c341bcdeca3f89f6a18fe2641ce9dc81e9fa8961e8422a41909a2b006948a246`.
  [Journal article](https://doi.org/10.2140/pjm.2017.290.199)
- S. Takeda, *Metaplectic tensor products for automorphic representations of
  GL̃(r)*, Canad. J. Math. 68 (2016), 179–240, (5.1) and Proposition 5.2
  on printed pp. 215–216 (PDF pp. 37–38), with the final equality of the
  proof on printed p. 217 (PDF p. 39). Registered source
  `takeda-2016-metaplectic-tensor-products-automorphic-gl`, SHA-256
  `59cd06c7d2136ebc1bae715cfaaed1522f7f27b69c105f07c22b77ab045d0372`.
  [Journal article](https://doi.org/10.4153/CJM-2014-046-2)
