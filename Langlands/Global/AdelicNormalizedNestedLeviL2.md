# Square-integrable normalized nested Levi slices

## Statement

Let `t : NestedLeviParabolic fam J₁ J` be nested Levi parabolic data: `t.P` is the
parabolic `P_{J₁} ∩ M_J` of the Levi `M = M_J`, with Levi `t.M`. Fix subgroups
`K` of `G(𝔸)` and `K_M` of `M(𝔸)` and a matrix representation `rho` of `G`. `NormalizedNestedLeviL2Statement` has the following hypotheses.

- `J₁ ≤ J`.
- `K` is a maximal compact subgroup of `G(𝔸)`, Iwasawa for the minimal parabolic,
  with maximal compact trace on every standard Levi; `K_M` is compact and its
  image in `G(𝔸)` lies in `K`; `rho` is a closed embedding.
- An isomorphism `c : t.M ≅ M_{J₁}` compatible with the two embeddings into `G`.
- The half-modulus identity: for every adelic point `m` of `t.M`,
  \(\delta_{P_{J_1}}^{1/2}(c(m)) = \delta_{P_J}^{1/2}(m)\,\delta_{t.P}^{1/2}(m)\),
  where the half moduli are the characters `parameterPower` of the half-modulus
  parameters, evaluated at the images of `m` in the respective parabolics.
- `ψ` is a square-integrable inducing form on `P_{J₁}` for `K`
  (`IsSquareIntegrableInducedForm`).

The conclusion: for every `k ∈ K`, the normalized Levi slice
`m ↦ normalizedLeviValue ψ m k` is a square-integrable inducing form on `t.P` for
`K_M` and the restriction of `rho` to `M`.

The isomorphism and the half-modulus identity are hypotheses of this statement.
For the intrinsic presentation, `exists_intrinsicPresentation_leviIso` in
`AdelicNestedParabolicIntrinsicPresentation` supplies the compatible Levi
isomorphism.

## Proof

Automorphy of the slice is `normalizedNestedLeviAutomorphy`.

For the covariance under the split component of `t.M`: by the half-modulus
identity, the slice normalized once more by \(\delta_{t.P}^{-1/2}\) at a point `m`
of `t.M` is the normalized slice of `ψ` for `P_{J₁}` at `c(m)`, multiplied by the
inverse half modulus of `P_J` at the remaining argument. The covariance of `ψ`
under the split component of `M_{J₁}` therefore gives that of the slice.

For square integrability: the normalized slices of `ψ` for `P_{J₁}` at the points
of the compact `K` are finite combinations of finitely many fixed slices, with
coefficients continuous in the point of `K` (`normalizedLeviSliceBasis`), and each
fixed slice is square integrable on the canonical quotient of `M_{J₁}`
(`memLp_normalizedLeviValue_slice`). The isomorphism `c` transports the canonical
quotient measure of `t.M` to a multiple of that of `M_{J₁}`
(`map_canonicalMeasure`). On `K_M` the half modulus of `P_J` is trivial, so the
function on `K_M ×` (canonical quotient of `t.M`) that defines the norm of the
slice is a finite sum of products of a bounded continuous function on `K_M` and a
transported square-integrable slice. Such a sum is square integrable for the
product of the Haar probability measure of `K_M` and the canonical quotient
measure.

## Source

P. Delorme, *On the spectral theorem of Langlands*, Adv. Math. 426 (2023) 109107,
§4.1, p. 16: for `φ ∈ A²_P(G)`, the relative Eisenstein series `E^Q_P(·, φ, λ)` is
characterized in (4.1) by the Eisenstein series `E_{P ∩ M_Q}(·, φ_{M_Q, k}, λ)` of
the Levi, to which the theory of Eisenstein series of square-integrable forms is
applied. This requires `φ_{M_Q, k} ∈ A²_{P ∩ M_Q}(M_Q)`, which the source uses
without statement and which is proved here.
