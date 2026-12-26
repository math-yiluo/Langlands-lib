# The differential of an isomorphism after base change

This module concerns the Library Lie algebras `Additive (lieKernel G A)` of affine group schemes
over `Spec R` (the kernel of the reduction `G(A[ε]) → G(A)`) and the tangent maps
`targetMapLinear f A` of homomorphisms `f : G ⟶ H` (postcomposition of dual-number points with
`f`). The differential of an isomorphism `φ : G ≅ H` is the linear equivalence
`targetEquiv φ A` of `Langlands.GroupScheme.Rational.CrossTorusLieTransport`.

## Declarations

- `baseChangeIsoDifferential k K φ`: for group schemes `G`, `S` over `Spec k`, a `k`-algebra
  `K`, and an isomorphism `φ : G_K ≅ S_K` of the base changes along `Spec K → Spec k`, the
  `K`-linear equivalence `Lie(G)(K) ≃ Lie(S)(K)` obtained by composing the comparison
  `(kernelBaseChangeLinearEquiv k K G K).symm : Lie(G)(K) ≃ Lie(G_K)(K)`, the differential
  `targetEquiv φ K`, and `kernelBaseChangeLinearEquiv k K S K : Lie(S_K)(K) ≃ Lie(S)(K)`
  (`baseChangeIsoDifferential_apply`).
- `baseChangeIsoDifferential_adjoint`: let `ψ : G(K) ≃* S(K)` be a group isomorphism of
  `K`-points such that, after identifying `G(K)` with the `K`-points of `G_K` by
  `affinePointsBaseChangeMulEquiv`, `ψ x` corresponds to `φ` applied to the point corresponding to
  `x` (this is the compatibility in `IsBaseChangePointIso`). Then for every `g ∈ G(K)` and
  `x ∈ Lie(G)(K)`,
  `baseChangeIsoDifferential k K φ (Ad(g) x) = Ad(ψ g) (baseChangeIsoDifferential k K φ x)`.

## Proof

For the adjoint compatibility, write `g'` for the `K`-point
of `G_K` corresponding to `g`; `affineBaseChangeEquiv_affinePointsBaseChangeMulEquiv` shows that
`affineBaseChangeEquiv` carries `g'` back to `g`, and, applied to the hypothesis on `ψ`, that it
carries `φ(g')` to `ψ g`. The comparison `kernelBaseChangeLinearEquiv` intertwines the adjoint
action of a point of the base change with that of its image under `affineBaseChangeEquiv`
(`kernelBaseChangeLinearEquiv_adjoint`), and the tangent map of `φ` intertwines `Ad(g')` with
`Ad(φ(g'))` (`SplitExistence.targetMapLinear_adjoint`). Composing these three compatibilities gives
the identity.
