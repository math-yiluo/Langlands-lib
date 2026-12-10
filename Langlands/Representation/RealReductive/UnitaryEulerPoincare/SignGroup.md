# From Lie algebra intertwiners to group intertwiners on connected linear groups

The module `Langlands.Representation.RealReductive.UnitaryEulerPoincare.SignGroup` proves that on a
connected linear Lie group a linear map that intertwines the derivatives of two
finite-dimensional representations along every one-parameter subgroup intertwines the
representations, and that `U(p, q)` and `GL_n(ℂ)` are connected.

## Results

- `expG_smul_zero`: the one-parameter subgroup `t ↦ expG (t X)` of an `IsExpLieAlgebra` structure is
  `1` at `t = 0`.
- `intertwines_of_isExpLieAlgebra h hconn ρ τ P Q hρ hτ e he g v`: let `H` be a linear group with
  exponential Lie algebra `L` (`IsExpLieAlgebra H L`,
  `Langlands.Geometry.Manifold.LinearLieGroup`), every element of `H` in the identity component,
  `ρ`, `τ` representations of `H` on finite-dimensional `V` and on `W`, whose matrix coefficients
  `t ↦ ℓ(ρ(exp tX) v)` and `t ↦ ℓ(τ(exp tX) w)` have derivatives `ℓ(P X v)` and `ℓ(Q X w)` at `0`.
  If `e (P X v) = Q X (e v)` for all `X` and `v`, then `e (ρ g v) = τ g (e v)` for all `g ∈ H`.
- `hasDerivAt_exp_entry`: the entries of `t ↦ exp(tX)` have the entries of `X` as derivatives at `0`.
- `isUnitaryTangent_expG`, `isComplexTangent_expG`: the one-parameter subgroups of `U(p, q)` and of
  `GL_n(ℂ)` are tangent curves in the sense of `IsUnitaryTangent` and `IsComplexTangent` of
  `Langlands.Shimura.Unitary.HarrisClozelRealPlaceInputs`.
- `mem_connectedComponentOfOne_unitary p g`: `U(p, q)` is connected.
- `mem_connectedComponentOfOne_top g`: `GL_n(ℂ)` is connected: the complex line through `1` and `g`
  meets the singular matrices in finitely many points, so `1` and `g` are joined by a path of
  invertible matrices.

## Proof of `intertwines_of_isExpLieAlgebra`

The set `K` of `g` with `e ∘ ρ(g) = τ(g) ∘ e` is a subgroup of `H`. For each `X`, the
one-parameter subgroups `t ↦ ρ(exp tX)` and `t ↦ τ(exp tX)` have intertwined derivatives at `0`,
so `intertwines_oneParameter_of_derivatives`
(`Langlands.Representation.Archimedean.OneParameterRepresentationIntertwiner`) gives
`e ∘ ρ(exp tX) = τ(exp tX) ∘ e` for all `t`. So `K` contains the image of the exponential map,
whose generated subgroup is the identity component (`IsExpLieAlgebra.closure_range_expG`,
`Langlands.Geometry.Manifold.LinearLieGroup.ExponentialGeneration`); by `hconn`, `K = H`. The
connectedness of `U(p, q)` uses the paths `exists_pi_signatureUnitary_curve` of
`Langlands.Representation.RealReductive.Instances.UnitaryConnectedRealPointsProof`.

## Sources

This is the standard fact that a representation of a connected Lie group is determined by its
differential; it is used in the item *(0)* of the derivation in the Markdown page of
`UnitaryEulerPoincareAssociationStatement` ("Its restriction to `U` is `ξK`, because `U(p, q)` is
connected and both have differential `ξ`").
