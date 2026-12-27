# Isometries of centralizers from inner identifications of tori

Let `F` be an infinite field and `K / F` an extension with `K` algebraically closed, `G` a
connected reductive group over `F` and `S` an affine group locally of finite type over `F`. Let
`φ : G_K ≅ S_K` be an isomorphism of base changes inducing `ψ : G(K) ≃* S(K)` on `K`-points
(hypothesis `hψ`), and write `dφ = Lie.baseChangeIsoDifferential F K φ` for its differential.
Let `B` be an `Ad(G(F))`-invariant bilinear form on `Lie(G)(F)` and `D` a bilinear form on
`Lie(S)(F)` whose extension of scalars `D_K = formExtension D K` equals the transported form
`transportedForm B φ`, `(y, y') ↦ B_K(dφ⁻¹ y, dφ⁻¹ y')`. Such a `D` exists when the Galois
conjugates of `ψ` differ from `ψ` by inner automorphisms (`exists_transport_form`).

The module shows that an identification of the tori of regular charts which, over `K`, is the
twist followed by an inner automorphism, induces an isometry of the centralizers. This is the
compatibility of invariant pairings with the inner identifications `OrdinaryContext.InnerAt` of
an ordinary endoscopic context.

## Declarations

- `lieKernelMapLinear_targetMapLinear_eq`: for homomorphisms `f : T → G` and `g : T → S` with
  `g(t) = c ψ(f(t)) c⁻¹` for all `t ∈ T(K)` (one `c ∈ S(K)`), and `T_K` reduced, the extension to
  `K` of `dg(t)` is `Ad(c)(dφ(df(t)_K))` for every `t` in the Lie algebra of `T` over `F`.
- `isReduced_baseChange_of_smooth K M`: the base change to `K` of a smooth group scheme `M`
  over `F` is reduced.
- `RegularChart.smooth`: the torus of a chart is smooth over `F`.
- `RegularChart.isReduced_baseChange K X`: the base change to `K` of the torus of a chart is
  reduced.
- `RegularChart.isometry_of_inner`: let `X` be a chart of `x ∈ Lie(G)(F)`, `Z` a chart of
  `z ∈ Lie(S)(F)`, and `a : X.T ≅ Z.T` an isomorphism of their tori with
  `Z.i(a(t)) = c ψ(X.i(t)) c⁻¹` for all `t ∈ X.T(K)` and one `c ∈ S(K)`. Then there is a linear
  equivalence `e : Cartan G x ≃ Cartan S z` induced by `a` (`X.Induces Z a e`) with
  `D(e v, e w) = B(v, w)` for all `v, w ∈ Cartan G x`.

## Proofs

`lieKernelMapLinear_targetMapLinear_eq` moves the extension of scalars past the tangent maps
(`lieKernelHomLinear_map`) and applies the identity of tangent maps over `K`,
`dg = Ad(c) ∘ dφ ∘ df`, of `targetMapLinear_eq_adjoint_baseChangeIsoDifferential`.

Smoothness is stable under base change (`MorphismProperty.pullback_snd`), and a smooth scheme
over a field is reduced
(`Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field`); this is
`isReduced_baseChange_of_smooth`. The torus of a chart is a torus, so connected reductive and
smooth, which gives `RegularChart.isReduced_baseChange`.

For `RegularChart.isometry_of_inner`, take the equivalence `e` of `RegularChart.exists_induces`.
For `u ∈ Cartan G x` it provides `t ∈ Lie(X.T)(F)` with `u = dX.i(t)` and
`e u = d(Z.i ∘ a)(t)` (`Lie.targetMapLinear_comp`). The hypothesis is the identity
`(Z.i ∘ a)(t) = c ψ(X.i(t)) c⁻¹` on `K`-points, so the first lemma gives
`(e u)_K = Ad(c)(dφ(u_K))`, where `_K` denotes extension of scalars to `K`. Then

`D(e v, e w) = D_K((e v)_K, (e w)_K) = transportedForm B φ (Ad(c) dφ(v_K), Ad(c) dφ(w_K))`
`= transportedForm B φ (dφ(v_K), dφ(w_K)) = B_K(v_K, w_K) = B(v, w)`

in `K`. The outer equalities hold because the extension of a form takes the old values on
vectors from `F` (`formExtension_base`). The middle ones are the `Ad(S(K))`-invariance of the
transported form (`transportedForm_adjoint`, which uses that `F` is infinite and `G` connected
reductive) and `transportedForm_differential`. The algebra map `F → K` is injective, so
`D(e v, e w) = B(v, w)` in `F`.
