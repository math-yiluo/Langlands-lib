# Takeda's properties of the global metaplectic tensor product

The theorem `Langlands.Covering.GenuineAutomorphic.globalMetaplecticTensorProduct` proves
`GlobalMetaplecticTensorProductStatement.{u, v, w}` from
`Langlands.Covering.GlobalMetaplecticTensorProductStatements`. The
[statement page](GlobalMetaplecticTensorProductStatements.md) gives the notation. The statement
is the conjunction of five statements, each with its own hypotheses.

1. `CoveredBlockProductStatement`: with power-block commutation, the ordered product
   `∏_i H_i → H` is multiplicative. It is surjective when the rank is positive and `p` is
   surjective.
2. `BlockRestrictionTensorDescentStatement`: functions in the span of products of restricted
   genuine block functions descend through the ordered product.
3. `MetaplecticTensorRestrictionRationalInvariantStatement`: the descended space `σ` is left
   invariant under the lifted rational Levi.
4. `MetaplecticInducedFunctionsAutomorphicStatement`: the induced space `Π` lies in the smooth
   automorphic forms (Takeda's inclusion (3.13)).
5. `MetaplecticInducedFunctionsCuspidalStatement`: when every block space consists of cuspidal
   functions, each induced function is cuspidal along the standard maximal block parabolic
   subgroups of each factor of the Levi.

The theorem is unconditional. Every hypothesis appears inside the component statements.

## Proof

The proof is the anonymous constructor of the conjunction. Each slot is filled by the theorem
that proves that component:

| Component | Theorem | Module |
| --- | --- | --- |
| `CoveredBlockProductStatement.{u, v}` | `coveredBlockProduct_mul_surjective` | [`Langlands.Covering.CoveredBlockProductProof`](CoveredBlockProductProof.md) |
| `BlockRestrictionTensorDescentStatement.{u, v, w}` | `blockRestrictionTensorDescent` | [`Langlands.Covering.BlockRestrictionTensorDescent`](BlockRestrictionTensorDescent.md) |
| `MetaplecticTensorRestrictionRationalInvariantStatement.{u, v}` | `metaplecticTensorRestrictionRationalInvariant` | [`Langlands.Covering.MetaplecticTensorRestrictionRationalInvariantProof`](MetaplecticTensorRestrictionRationalInvariantProof.md) |
| `MetaplecticInducedFunctionsAutomorphicStatement.{u, v, w}` | `metaplecticInducedFunctionsAutomorphic` | [`Langlands.Covering.MetaplecticInducedFunctionsAutomorphicProof`](MetaplecticInducedFunctionsAutomorphicProof.md) |
| `MetaplecticInducedFunctionsCuspidalStatement.{u, v}` | `metaplecticInducedFunctionsCuspidal` | [`Langlands.Covering.GlobalMetaplecticTensorProductCuspidality`](GlobalMetaplecticTensorProductCuspidality.md) |

All five theorems are in the namespace `Langlands.Covering.GenuineAutomorphic`. Lean infers
their universe arguments from the conjunction's universes `u`, `v` and `w`. The pages linked
above describe the proofs.

## Scope

The theorem claims only the five statements. As the statement page explains, the last component
gives cuspidality only along the standard maximal block parabolic subgroups. To obtain Takeda's
inclusion of `Π` in the cusp forms, one also needs the comparison with all proper parabolic
subgroups of the Levi, and that comparison is not formalized. Like the statement module, this
file states nothing on irreducibility, square integrability or unitarity.

## Source correspondence

- S. Takeda, *Remarks on metaplectic tensor products for covers of GL_r*, Pacific J. Math. 290
  (2017), 199–230, §3: the global construction on p. 211; (3.10) and the descent and rational
  invariance of `V_{σ_1} ⊗ ⋯ ⊗ V_{σ_k}` on p. 213; and (3.13) and the cuspidal part of
  Proposition 3.14 on p. 214 (printed page = PDF page + 197). Registered source
  `takeda-2017-remarks-metaplectic-tensor-products`.
  [Journal article](https://doi.org/10.2140/pjm.2017.290.199)
- S. Takeda, *Metaplectic tensor products for automorphic representations of GL̃(r)*, Canad. J.
  Math. 68 (2016), 179–240, (5.1) and Proposition 5.2, pp. 215–216 (printed page = PDF page +
  178). Registered source `takeda-2016-metaplectic-tensor-products-automorphic-gl`.
  [Journal article](https://doi.org/10.4153/CJM-2014-046-2)
