# The first classes of adelic conjugates are torus variations

This module proves the forward half of `Langlands.Stabilization.Elliptic.OrbitVariationStatement`.
This is the first step of the proof of Theorem 6.6 in Kottwitz, *Stable trace formula: elliptic
singular terms*, Math. Ann. 275 (1986), §6.4. Notation is as in `GeometricAdeleGalois`:
`B = F̄ ⊗_F 𝔸_F`, `σ(x)` is Galois conjugation through `F̄`, `d_B = r.derivedImage`, `T₀` is
the maximal torus and `T₁` the simply connected torus of `r.a`. The coefficient group of the
classes is `T₁(B)/T₁(F̄)`.

## Main result

`RegularDatum.isTorusVariation_of_hasFirstClass`: suppose `r` is regular elliptic,
`r.HasFirstClass γ y`, and `r.HasFirstClass (k γ k⁻¹) y'` for some `k ∈ G(𝔸)`. Then
`IsTorusVariation r.a (y' / y)` holds. That is, `y'/y` is the class of the image in
`T₁(B)/T₁(F̄)` of a locally constant cocycle `b` with values in `T₁(B)`, whose image in
`T₀(B)` is the coboundary `σ ↦ w · σ(w)⁻¹` of a point `w ∈ T₀(B)`.

## Proof

Let `g, g' ∈ D(B)` be the charts given by the two hypotheses:
`d_B(g) γ d_B(g)⁻¹ = ψ(γ₀) = d_B(g') (kγk⁻¹) d_B(g')⁻¹` in `G(B)`.

1. `exists_torusImage_eq`: `d_B(g') k d_B(g)⁻¹` commutes with `ψ(γ₀)`. The group identity is
   `mul_conj_commute_of_eq`. By the centralizer hypothesis
   (`RegularDatum.commute_geometricPoint_iff`) it equals `ψ_B(w)` for some `w ∈ T₀(B)`.
2. `exists_transport_variation`: fix `σ`. Let `(h, t)` and `(h', t')` be the data of the two
   hypotheses at `σ`, so that `transport(t) = d_B(g · σ(g)⁻¹ · h)`, and similarly for `t'`.
   By `exists_transport_eq_of_isDiscrepancy`, `d_B(h)⁻¹ d_B(h') = transport(ε)` for a diagonal
   `ε ∈ T₁(F̄)`. Conjugate the identity of step 1 by `σ`. Here `σ(k) = k`, since `k` is an
   adelic point (`TensorGaloisPoint.conjugate_extend`), and `σ(ψ_B(w)) = d_B(h) ψ_B(σ(w))
   d_B(h)⁻¹` (`conjugate_torusImage`). The group identity `inv_mul_mul_inv_eq_of_conj`, which
   uses that `ψ_B(w)` commutes with `transport(t)`, then gives
   `transport(t⁻¹ t' ε⁻¹) = ψ_B(w · σ(w)⁻¹)`.
3. `isTorusVariation_of_transport`: let `z` be a locally constant cocycle with values in
   `T₁(B)/T₁(F̄)`. Suppose that for each `σ` some `s_σ ∈ T₁(B)` has
   `transport(s_σ) = ψ_B(w · σ(w)⁻¹)` and maps to `z(σ)`. Then the class of `z` is a torus
   variation. The map `T₁(B) → T₀(B)` is injective, because the transport is
   (`RegularDatum.transport_injective`). So `s_σ` is the unique preimage `b(σ)` of
   `w · σ(w)⁻¹`. The cocycle identity `b(στ) = b(σ) · σ(b(τ))` follows from the coboundary
   identity in `T₀(B)`. Local constancy of `b` follows from that of `σ ↦ σ(w)`
   (`TensorGaloisPoint.conjugate_isLocallyConstant`, applicable since `T₀` is affine and of
   finite type, as a closed subgroup of the reductive group `G₀`).
4. In the main theorem, step 3 is applied to the cocycle `σ ↦ z'(σ) · z(σ)⁻¹` with
   `s_σ = t⁻¹ t' ε⁻¹` from step 2. The class of `ε` in the quotient is trivial. The class of
   this cocycle is `y'/y` by definition of the group law on `H¹`.
