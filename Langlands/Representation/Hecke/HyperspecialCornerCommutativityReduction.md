# Commutativity of the hyperspecial Hecke algebra from a Cartan decomposition and a torus inversion

`Langlands.Hecke.hyperspecialCornerCommutativity_of_cartan_of_torusInversion` derives
`Langlands.Hecke.HyperspecialCornerCommutativityStatement` from two propositions at universe `u`.
The Cartan hypothesis `hCartan` gives `G(F) = K · i(S(F)) · K` for each maximal split torus
`j : S → M` of the model, with `K = M.integralPoints` and `i = M.genericTorusMap S j`.
The inversion hypothesis `hInversion` gives one such torus and a continuous automorphism `θ`
of `G(F)` with `θ⁻¹(K) = K` and `θ(i(s)) = i(s)⁻¹` for every `s ∈ S(F)`.
The proof uses Gelfand's argument, mentioned by Getz–Hahn, *An Introduction to Automorphic
Representations* (2024), after Theorem 5.5.2 (printed p. 147, PDF p. 162).

## Proof

Fix `F`, `G`, a model `M` with connected reductive special fibre, a compact open subgroup `K`
with underlying subgroup `M.integralPoints`, a Haar measure `ν`, and two elements `f`, `g`
of `HeckeAlgebra.Corner ν K hK`. The proof uses the rational-point topology and Borel
σ-algebra specified by the target.

The equality of the underlying subgroups gives `θ⁻¹(K) = K`, and `θ` maps integral points
into integral points. The proof uses local compactness of `G(F)` and
`reductiveRationalPoint_secondCountable` for its topology. Mathlib's
`Measure.regular_of_isMulLeftInvariant`, applied to the compact set `K` with nonempty interior
and finite measure, gives regularity of `ν`. The preimage equality for `K` then gives
measure preservation by `Langlands.Hecke.measurePreserving_of_preimage_eq`.

The Cartan hypothesis takes the torus supplied by the inversion hypothesis, with both its
generic and special fibre maximality properties. It writes any `x ∈ G(F)` as
`x = k₁ · i(s) · k₂` with `k₁, k₂ ∈ K`. Therefore
`θ(x) = θ(k₁) · i(s)⁻¹ · θ(k₂) = (θ(k₁) k₂) · x⁻¹ · (k₁ θ(k₂))`, and both outer factors lie
in `K`. The Lean proof uses `map_mul`, torus inversion, `mul_inv_rev` and `group` for this
identity. The measure preservation and inverse double-coset condition give `f * g = g * f`
by `Langlands.Hecke.HeckeAlgebra.Corner.mul_comm_of_measurePreserving`.
