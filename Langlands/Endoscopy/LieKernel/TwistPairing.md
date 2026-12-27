# Transport of invariant forms through a twist

Let `F` be a field and `K / F` an extension, `G` and `S` affine group schemes locally of finite
type over `Spec F`, and `φ : G_K ≅ S_K` an isomorphism of their base changes along
`Spec K → Spec F` inducing `ψ : G(K) ≃* S(K)` on `K`-points (hypothesis `hψ`, the
compatibility of `IsBaseChangePointIso`). Write `dφ = Lie.baseChangeIsoDifferential F K φ` for
the differential `Lie(G)(K) ≃ Lie(S)(K)` and `B_K = formExtension B K` for the extension of
scalars of a bilinear form `B` on `Lie(G)(F)` (the form over `K` with the same Gram matrix in
the coordinate bases).

The module moves an invariant form on the Lie algebra of an inner form to the quasi-split form
through the twist over `K`. The Galois cocycle of the twist is inner and so does not disturb
invariance, and the transported form therefore descends to `F`.

## Declarations

- `transportedForm B φ`: the bilinear form `(y, y') ↦ B_K(dφ⁻¹ y, dφ⁻¹ y')` on `Lie(S)(K)`,
  that is `LinearMap.BilinForm.congr dφ B_K`.
- `transportedForm_apply`, `transportedForm_differential`: its values, and
  `transportedForm B φ (dφ x) (dφ x') = B_K(x, x')`.
- `transportedForm_adjoint`: if `F` is infinite, `G` is connected reductive and `B` is invariant
  under the adjoint action of `G(F)`, then `transportedForm B φ` is invariant under the adjoint
  action of `S(K)`.
- `transportedForm_galois`: if moreover `K` is algebraically closed, `G_K` is reduced, and
  `ψ(σ z) = c σ(ψ z) c⁻¹` for all `z ∈ G(K)` (for one `σ ∈ Aut(K/F)` and `c ∈ S(K)`), then
  `transportedForm B φ (σ y) (σ y') = σ (transportedForm B φ y y')`, where `σ` acts on
  `Lie(S)(K)` by `lieKernelMapLinear S σ.toAlgHom`.
- `exists_transport_form`: if in addition `K / F` is Galois and such a `c_σ` is given for every
  `σ`, there is a bilinear form `D` on `Lie(S)(F)` whose extension `D_K` is
  `transportedForm B φ`, so that `D_K(dφ x, dφ x') = B_K(x, x')` for all `x, x' ∈ Lie(G)(K)`
  (`transportedForm_differential`). It is invariant under the adjoint action of `S(F)`, symmetric if `B` is
  symmetric, and nondegenerate if `B` is nondegenerate.

## Proof

For `transportedForm_adjoint`, write the point of `S(K)` as `ψ g` and the vectors as `dφ x`,
`dφ x'`. The differential intertwines `Ad(g)` and `Ad(ψ g)`
(`Lie.baseChangeIsoDifferential_adjoint`), so the claim becomes the invariance of `B_K` under
`Ad(g)` for `g ∈ G(K)`. This is `formExtension_adjoint`, which uses that `G` is connected
reductive over the infinite field `F`, so that `G(F)` is Zariski dense.

For `transportedForm_galois`, write the vectors as `dφ x`, `dφ x'`. The identity
`Ad(c⁻¹)(dφ(σ x)) = σ(dφ x)` of `adjoint_baseChangeIsoDifferential_galois` turns
`σ(dφ x)` into `Ad(c⁻¹)(dφ(σ x))`. Invariance under `Ad(c⁻¹)` (`transportedForm_adjoint`)
removes the adjoint action, `transportedForm_differential` reduces the claim to
`B_K(σ x, σ x') = σ(B_K(x, x'))`, and this is the naturality of the extension of scalars
(`formExtension_map` for `σ`).

For `exists_transport_form`, the Galois-equivariant form `transportedForm B φ` is the extension
of a form `D` over `F` (`exists_formExtension_eq_of_galois`, which uses that `K / F` is Galois).
This is the first conclusion. Invariance of `D` under `S(F)` follows
from the invariance of `D_K` under the images of the points of `S(F)` in `S(K)`
(`adjoint_invariant_of_formExtension` and `transportedForm_adjoint`). If `B` is symmetric, so is
`B_K` (`formExtension_isSymm`), hence so is `D_K`, and `D` is symmetric because its extension is
(`isSymm_of_formExtension`). If `B` is nondegenerate, so is `B_K`
(`formExtension_nondegenerate_iff`). Transport along a linear equivalence keeps it
nondegenerate (`LinearMap.BilinForm.nondegenerate_congr_iff`), and `D` is nondegenerate because
`D_K` is (`formExtension_nondegenerate_iff` again).
