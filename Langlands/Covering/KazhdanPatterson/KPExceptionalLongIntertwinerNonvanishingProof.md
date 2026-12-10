# Proof of the nonvanishing of the normalized long intertwining operator at an exceptional point

The theorem `Langlands.KazhdanPatterson.kpExceptionalLongIntertwinerNonvanishing` proves
`Langlands.KazhdanPatterson.KPExceptionalLongIntertwinerNonvanishingStatement`: at an exceptional
point `ω` the normalized long intertwining operator `Ĩ_{w₀}(·, ω)` of Kazhdan and Patterson is not
zero, that is, `Ĩ_{w₀}(f₀, ω) ≠ 0` for some `f₀ ∈ 𝓕₀(ω)` (Kazhdan–Patterson, *Metaplectic forms*,
§II.1, pp. 110–114; §II.2, p. 118). The page of the statement describes the setting and the
notation.

The proof is a single application of two Library theorems at the same universe `u`:

1. `kpExceptionalLongIntertwinerNonvanishingReduction` (module
   `KPExceptionalLongIntertwinerNonvanishingReduction`) proves
   `KPExceptionalLongIntertwinerNonvanishingReduction`: the factorization of the long
   intertwining integral near an exceptional point,
   `KPExceptionalLongIntertwinerFactorizationStatement`, implies the nonvanishing statement. Its
   argument continues the factorization identity meromorphically from the dominant parameters to a
   neighbourhood of the exceptional point, and then computes `Ĩ_{w₀}(f, ω)(g)` as the limit of the
   normalized intertwining integral: it equals `a⁻¹ · E(0)`, where `a > 0` is the limit of the
   normalizing product of completed L-functions and `E(0) ≠ 0` is the value at the exceptional point
   of the holomorphic factor supplied by the factorization.
2. `kpExceptionalLongIntertwinerFactorization` (module
   `KPExceptionalLongIntertwinerFactorizationProof`) proves
   `KPExceptionalLongIntertwinerFactorizationStatement`.

Applying the first theorem to the second gives the statement. The mathematical content lies in
these two modules and the modules they use; their Markdown pages describe the arguments.
