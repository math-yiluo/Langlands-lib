# Invariant pairings transported through the inner twist of an ordinary context

Let `F` be a field of characteristic zero, `K` an algebraic closure of `F`, and
`C : OrdinaryContext K G S H` an ordinary endoscopic context with `G` connected reductive. The
context provides the inner twist `C.twist : G(K) ≃* S(K)`, which comes from an isomorphism of
base changes `G_K ≅ S_K` (`C.algebraic`), and a cochain `u` with values in the simply connected
cover of `S`, whose images `c_σ = coverPoints F K C.sc (C.u σ)` in `S(K)` satisfy the inner
twist condition `C.inner`.

The module proves the first half of the compatibility of invariant pairings with ordinary
endoscopic data, the half that concerns `G` and its quasi-split inner form `S`.

## Declarations

- `OrdinaryContext.twist_conjugate C σ z`: `ψ(σ z) = c_σ σ(ψ z) c_σ⁻¹` for `ψ = C.twist`,
  every `σ ∈ Aut(K/F)` and `z ∈ G(K)`, where `σ` acts on points by Galois conjugation.
- `OrdinaryContext.exists_pairing_inner hG C B`: for every invariant pairing `B : Pairing G`
  there is an invariant pairing `D : Pairing S` such that, whenever `C.InnerAt X Z a h` holds
  for charts `X` of `x ∈ Lie(G)(F)` and `Z` of `z ∈ Lie(S)(F)`, an isomorphism `a : X.T ≅ Z.T` and
  a point `h` of the simply connected cover, there is a linear equivalence
  `e : Cartan G x ≃ Cartan S z` with `X.Induces Z a e` and `D(e v, e w) = B(v, w)` for all
  `v, w ∈ Cartan G x`.

## Proofs

`twist_conjugate` applies `C.inner` at `σ` and the point `σ(ψ z)`. The condition
`ψ(σ ψ⁻¹(σ⁻¹ x)) = c_σ x c_σ⁻¹` there becomes the claim, since `σ⁻¹ σ (ψ z) = ψ z`.

For `exists_pairing_inner`, `K` is algebraically closed, `K / F` is Galois because `F` has
characteristic zero (`IsAlgClosure.isGalois`), and `F` is infinite. `G` is smooth, so its base
change to `K` is reduced (`isReduced_baseChange_of_smooth`). Let `φ : G_K ≅ S_K` be the
isomorphism of `C.algebraic`. The invariance of `B` under `G(F)` is invariance under the adjoint
action of the rational points, because the action of `rationalPoints G` on `Space G` is the
adjoint action through `AffineWeil.sectionsCoeffEquiv`, a bijection. With `twist_conjugate`,
`exists_transport_form` gives a form `D` on `Lie(S)(F)` whose extension to `K` is
`transportedForm B φ`. It is invariant under `S(F)`, symmetric and nondegenerate, so it is a
`Pairing S`. Finally `C.InnerAt X Z a h` is the hypothesis of `RegularChart.isometry_of_inner`
with `c = coverPoints F K C.sc h`, which gives the equivalence `e` and the isometry.
