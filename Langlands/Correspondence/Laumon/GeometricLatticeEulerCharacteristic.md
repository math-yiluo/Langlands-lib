# Comparison of Euler characteristics from an integral complex on the geometric fibre

## Coefficient data

Let `ℓ` be a prime and `E` a finite extension of `ℚ_ℓ` inside `ℚ̄_ℓ`, with ring of
integers `𝒪_E` and residue field `κ_E`. Let `Λ` be a field of characteristic `ℓ`, with
no finiteness assumption, together with a ring map `φ : 𝒪_E → Λ`. Its kernel contains the
maximal ideal of `𝒪_E`, so `φ` induces a map `κ_E → Λ`
(`integralResidueCoefficientMap`).

Let `k` be a field, `Y` a scheme over `k`, `Y_k̄` its geometric fibre over an algebraic
closure `k̄`, `K` a bounded constructible complex on `Y` with coefficients in the lifted
`ℚ̄_ℓ`, and `G` an étale sheaf of `Λ`-modules on `Y`.

## The model condition

`HasGeometricIntegralModel` asks for a bounded constructible complex `T` on `Y_k̄` with
coefficients in `𝒪_E` and a bounded below étale complex `B` of sheaves of `κ_E`-modules on
`Y_k̄`, together with three isomorphisms:

- the rationalization of `T` is the geometric pullback of `K`;
- the derived reduction of `T` modulo the maximal ideal is the pro-étale realization of `B`;
- the left derived extension of scalars of `B` along the induced map `κ_E → Λ` is the
  geometric pullback of `G`, placed in degree zero.

The condition is stated for any base field `k`.

## The Euler characteristic equality

`compactEulerCharacteristic_eq_of_geometricIntegralModel` has the following scope. Let `k`
be a finite field whose characteristic is different from `ℓ`, and let `Y` be separated and
of finite type over `k` (locally of finite type and quasi-compact). If the model condition
holds, the compact-support Euler characteristic of `G` with torsion coefficients,
`Σ_i (-1)^i dim_Λ H^i_c(Y_k̄, G)`, equals the compact-support Euler characteristic of `K`
computed from its Weil realization, `Σ_n (-1)^n dim H^n_c(Y_k̄, K)`. Both sums use the
numerical rank `Module.finrank`.

The proof works with one bounded finite free complex. The integral compactly supported
point complex of `T` is perfect and therefore has a bounded finite free model over the ring
of integers. The rational and residue comparison theorems compute their respective
cohomology finranks from the two scalar extensions of this model. Summing these degreewise
equalities gives equality of the Euler characteristics, since each complex has the same
alternating sum of term ranks.
