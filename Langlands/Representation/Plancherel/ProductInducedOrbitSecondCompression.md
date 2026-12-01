# Orbit coefficients along inverse powers as matrix coefficients of a compression

Module `Langlands.Representation.Plancherel.ProductInducedOrbitSecondCompression`.

## Setting

`P = M U` is a closed subgroup of `G` with a semidirect decomposition, `K` is a compact open
subgroup with `G = P K`, and `π` is an irreducible admissible representation of `M` that is
square integrable modulo a central subgroup `C`. Several results also assume that `P \ G` is
compact. For a representative `A` of the unitary unramified orbit of `π`, the fiber at `A` is
the representation `productInducedCoefficientObject` of `G × G`. It is isomorphic to
`I_P^G A ⊠ I_P^G Ã` (`normalizedProductInductionTensorEquiv`). Here `Ã` is the contragredient
of `A`, and `I_P^G` is normalized induction. A section `s` of the smooth orbit
representation `productInducedSmoothOrbitRepresentation` has a value `s(A)` in each fiber.
Its orbit coefficient `E(s)_ω = unitaryOrbitCoefficientMap ... s ω` is a function on `G` for
each point `ω` of the discrete-series orbit. At the orbit point of `A` it is the coefficient
of `s(A)` (`unitaryOrbitCoefficientMap_representative`).

For a compact open subgroup `H` and `b ∈ G`, `compressedAction ... H b` is the compression
`v ↦ e_H b v` of `b` on the `H`-fixed vectors. An Iwahori contraction `b` for `H`
(`IsIwahoriContraction H N L Nbar b`) is the setting of the Jacquet-module compression
lemmas.

## Main results

* **A compression eigenvalue gives a central exponent**
  (`Langlands.Jacquet.exists_centralExponent_of_compression_hasEigenvalue`). Let `A` be an
  admissible smooth representation of `Γ`, let `M` normalize the closed subgroup `N`, with an
  Iwahori contraction basis for `(N, M, N̄)`, and let `z` be central in `M` and an Iwahori
  contraction for a compact open `K`. Every nonzero eigenvalue `μ` of the compression of `z`
  on the `K`-fixed vectors of `A` gives a central exponent `χ` of the normalized Jacquet
  module of `A` along `N` with `χ(z) = δ_N(z)^{-1/2} μ`. Here `δ_N(z)^{-1/2}` is
  `HaarModulus.closedInverseHalfCharacter N hN M hMN z`.
* **Fixed fiber vectors** (`section_mem_fixedVectors_fiber`). If `s` is fixed by `(k, 1)` and
  by `(1, k)` for every `k ∈ H`, then `s(A)` is fixed by `H × H` in the fiber at `A`.
* **The identity coefficient** (`fixedFiberIdentityCoefficient A H`). This is the linear form
  on the `H × H`-fixed vectors of the fiber at `A` that sends a vector to the value at `1` of
  its coefficient.
* **Orbit coefficients along inverse powers**
  (`unitaryOrbitCoefficient_inv_pow_eq_fixedFiber`). Let `s` be fixed by `H` in both factors
  and let `b` be an Iwahori contraction for `H`. Let `T_A` be the compression of `(1, b)` on
  the `H × H`-fixed vectors of the fiber at `A`. Then, for every `n`,
  `E(s)_{ω_A}(b⁻ⁿ) = ℓ_A(T_Aⁿ s(A))`, where `ω_A` is the orbit point of `A` and `ℓ_A` the
  identity coefficient.
* **Finite fixed dimension** (`finiteDimensional_fixedVectors_fiber`). If `M` has a cofinal
  family of compact open subgroups, then the `H × H`-fixed vectors of each fiber are
  finite-dimensional. A bound on their dimension common to all fibers is a separate result,
  `finrank_fixedVectors_fiber_le` (module `ProductInducedOrbitFixedDimension`), for `H ≤ K`.
* **Eigenvalues on the contragredient side**
  (`hasEigenvalue_inducedContragredient_of_fixedFiber`). Every eigenvalue of the compression
  of `(1, b)` on the `H × H`-fixed vectors of the fiber at `A` is an eigenvalue of the
  compression of `b` on the `H`-fixed vectors of `I_P^G Ã`.
* **Continuity of the weak part over the orbit**
  (`continuous_weakPart_of_unitaryOrbitCoefficient`). Let `s` be fixed by `H ≤ K` in both
  factors and let `b` be an Iwahori contraction for `H`. Let `c₀` and `c₁ ≠ 0` be complex
  numbers and `0 ≤ θ < 1`. Suppose that for every representative `A` and every eigenvalue
  `ev` of the compression of `b` on the `H`-fixed vectors of `I_P^G Ã`, `|c₁ ev| = 1` or
  `|c₁ ev| ≤ θ`. Let `F_ω` (one for each orbit point `ω`) be functions on a group `M'` that
  are right finite for the image of `j : ℤ → M'`, and let `x ∈ M'`. Suppose that for every
  `ω` there is `N_ω` with `F_ω(x j(n)) = c₀ c₁ⁿ E(s)_ω(b⁻ⁿ)` for all `n ≥ N_ω`. Then
  `ω ↦ weakPart j (F_ω) x` is continuous on the orbit.

## Proofs

*Central exponent.* Take an eigenvector `x` of the compression. Its image in the Jacquet
module is nonzero (`jacquet_mk_ne_zero_of_compression_eigenvector`, module
`NormalizedJacquetCompressionSpectrumProof`). The compression of `z` and `z` itself have the
same image in the Jacquet module (`mk_compressedAction_of_iwahoriContraction`). So the image
of `x` is an eigenvector of `z` with eigenvalue `μ` in the unnormalized Jacquet module, and
with eigenvalue `δ_N(z)^{-1/2} μ` after the normalizing twist. The normalized Jacquet module
is admissible (`isAdmissible_normalizedJacquetFunctor_obj_of_iwahoriContraction`), and
`exists_centralExponent_of_generalized_eigenvector` (module `CentralEigenvalueDetectionProof`)
gives the central exponent `χ` with that value at `z`.

*Fixed fiber vectors.* `(k₁, k₂) = (k₁, 1)(1, k₂)`, and both factors fix `s`, so they fix its
value at `A`.

*Orbit coefficients along inverse powers.* By `unitaryOrbitCoefficientMap_representative`, the
orbit coefficient at `ω_A` is the coefficient `c_A` of `s(A)`. The coefficient satisfies
`c_A((g₁, g₂) v)(g) = c_A(v)(g₂⁻¹ g g₁)` (`CompactInduction.coefficientMap_action`). The
second-factor lemma `coefficient_compressedAction_inr_pow` (module `ProductFactorCompression`)
then gives `c_A(T_Aⁿ v)(1) = c_A(v)(b⁻ⁿ)` for every `H × H`-fixed `v`.

*Finite fixed dimension.* `I_P^G A` and `I_P^G Ã` are admissible
(`normalizedInductionFunctor_obj_isAdmissible`; `Ã` is admissible by
`SmoothRep.isAdmissible_contragredient_iff`). The fiber is their tensor product
(`normalizedProductInductionTensorEquiv`), and `finiteDimensional_fixedVectors_of_tensorEquiv`
(module `ProductFactorCompression`) concludes.

*Eigenvalues on the contragredient side.* An eigenvector `Y` of `T_A` is fixed by `1 × H`
(`mem_fixedVectors_inr_of_mem_prod`). Its compression by `(1, b)` on the `1 × H`-fixed vectors
equals its compression on the `H × H`-fixed vectors (`compressedAction_prod_inr_coe`). So `Y`
is an eigenvector of the compression of `b` for the second factor alone. Through the tensor
decomposition of the fiber, `hasEigenvalue_of_tensorEquiv_inr` (module
`ProductFactorCompression`) moves the eigenvalue to `I_P^G Ã`.

*Continuity of the weak part.* Choose a representative `A_ω` of each orbit point
(`unitaryOrbitRepresentativeDiscreteSeriesOrbit_surjective`). Put `V_ω` equal to the
`H × H`-fixed vectors of the fiber at `A_ω`, `T_ω = c₁ T_{A_ω}`, `v_ω = s(A_ω)` and
`ℓ_ω = c₀ ℓ_{A_ω}`. Then:

- each `V_ω` is finite-dimensional, of dimension at most that of the `H × H`-fixed vectors of
  the compact picture (`finrank_fixedVectors_fiber_le`, module
  `ProductInducedOrbitFixedDimension`, which needs `H ≤ K`);
- `ℓ_ω(T_ωⁿ v_ω) = c₀ c₁ⁿ E(s)_ω(b⁻ⁿ)` for every `n`, by the inverse-power identity;
- an eigenvalue `ev` of `T_ω` gives the eigenvalue `c₁⁻¹ ev` of `T_{A_ω}`, hence of the
  compression of `b` on `I_P^G Ã_ω`, so `|ev| = |c₁ (c₁⁻¹ ev)|` is `1` or at most `θ`;
- `ω ↦ E(s)_ω(b⁻ⁿ)` is continuous for each `n` (`continuous_unitaryOrbitCoefficient`, module
  `ProductInducedOrbitCoefficientSmoothness`).

`continuous_weakPart_of_compression` (module `WeakPartRecurrence`) then gives the continuity
of `ω ↦ weakPart j (F_ω) x`.

## Relation to the source

These lemmas serve the continuity in the orbit parameter of the weak constant terms of orbit
coefficients. Waldspurger states this continuity for smooth sections as part of Lemma
VI.2.1(ii) (p. 296, proof pp. 297–298). His proof writes the weak constant term of a
specialized generator as a regular rational function on `Im X(M)`. Here the values of the
coefficient along the inverse powers of `b` are written as matrix coefficients of
compressions of `(1, b)` of uniformly bounded size. The spectral hypothesis on the
compressions of `b` on the contragredient induced representations replaces the rational
dependence on the parameter.

[J.-L. Waldspurger, La formule de Plancherel pour les groupes p-adiques, d'après
Harish-Chandra, J. Inst. Math. Jussieu 2 (2003), 235–333](https://doi.org/10.1017/S1474748003000082),
Lemma VI.2.1, printed pp. 296–298.
