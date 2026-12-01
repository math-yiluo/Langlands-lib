# Decay of the positive constant term of the compressed sections

Module
`Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketPositiveConstantTermDecayProof`,
namespace `Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing`.

The module proves `OppositePositiveConstantTermDecayStatement` (module
`RationalSemistandardWavePacketWeakIntegralInputs`), which is Waldspurger's bound (4) in the
proof of Proposition VI.4.1 (J.-L. Waldspurger, La formule de Plancherel pour les groupes
p-adiques, d'après Harish-Chandra, J. Inst. Math. Jussieu 2 (2003), 235–333, p. 308), in the
form with a geometric factor `rⁿ`.

## The proved statement

`oppositePositiveConstantTermDecay C hindex Q hK hPK ρ hi :
OppositePositiveConstantTermDecayStatement C hindex Q hK hPK ρ hi`.

In words: let `τ` be a unit with `τⁿ → 0`, `t` a component, `q` a semistandard index with
presenting cocharacter `χ = (C.presentation q).hom`, and `a = χ(τ)`, a point of the literal Levi
`M'` of `q`. Let `H` be a compact open subgroup of `G(F)` with an Iwahori factorization
`H = (H ∩ Ū')(H ∩ M')(H ∩ U')` contracted by `a`, where `U'` is the radical of `q` and
`Ū' = U(χ⁻¹)(F)`. Let `w` be a section fixed by `H` in both factors, and write `T` for the
compressed action of `a` on the `H`-fixed sections of the first factor. Then there are `N`,
`A` and `0 ≤ r < 1` such that for all `n ≥ N` and all orbit points `ω`,

`‖oppositePositiveConstantTerm (C.presentation q) τ (E(Tⁿ w)_ω) (χ⁻¹(τ)ⁿ)‖ ≤ A δ_{U'}(a)^{n/2} rⁿ`,

where `E(·)_ω` is `C.componentCoefficient t · ω`, and `oppositePositiveConstantTerm` is the
positive part, along the powers of `χ⁻¹(τ) = a⁻¹`, of the constant term along
`P̄' = P(χ⁻¹)`.

## Auxiliary results of the module

- `norm_le_of_norm_inv_mul_le hs hw h`. Let `s > 0`, `‖w‖ = s⁻¹`, and suppose `‖w x‖ ≤ 1`,
  with `‖w x‖ ≤ θ` whenever `‖w x‖ < 1`. Then `‖x‖ ≤ s`, and `‖x‖ ≤ s θ` whenever `‖x‖ < s`.
- `semistandardUnipotentModulus_apply q m`: `semistandardUnipotentModulus q m` is the modulus
  character `HaarModulus.closedRestrictCharacter` of the conjugation action of `levi q` on
  `radical q`, evaluated at `m`. It holds by definition.
- `positivePart_zero_fun j`: the positive part of the zero function is zero.
- `norm_positivePart_dynamicConstantTerm_le χ τ f n hP h`. Let `c = χ(τ)` and `P ≥ 0`.
  Suppose that every function `s` on `ℤ` that is right finite for the translations of `ℤ` and
  satisfies `s(k) = δ^{1/2}(c)^{-k} f(cᵏ)` for all large natural `k` has
  `‖positivePart (MonoidHom.id _) s (ofAdd n)‖ ≤ P`. Here `δ^{1/2}` is
  `Jacquet.dynamicHalfModulus χ`. Then the positive part along the powers of `c` of the
  constant term `Jacquet.dynamicConstantTerm χ τ f` has modulus at most `P` at `cⁿ`.
- `exists_componentCoefficient_positivePart_bound`, with variant
  `exists_componentCoefficient_positivePart_bound'`. Let `z = χ(τ)` be a central point of
  `levi q` that contracts `H`, and `c₀ = δ_{U'}(z)^{1/2}`. For a section `w` fixed by `H` in
  both factors there are `N₀`, `B ≥ 0` and `0 ≤ r < 1` such that, for every orbit point `ω` and
  every `n ≥ N₀`, every right-finite function `s` on `ℤ` that equals
  `k ↦ c₀⁻ᵏ E(Tⁿ w)_ω(z⁻ᵏ)` for all large `k` has positive part at most `B c₀ⁿ rⁿ` at `n`.
  The first form writes the modulus as `HaarModulus.closedRestrictCharacter`, the second as
  `semistandardUnipotentModulus q`.

## Proof

`norm_positivePart_dynamicConstantTerm_le`. If `f` has no right-finite constant term
(`Jacquet.HasDynamicConstantTerm`), then `Jacquet.dynamicConstantTerm χ τ f = 0` and its
positive part is `0 ≤ P`. Otherwise the constant term `f_P` is right finite for the powers of
`c` (`HasDynamicConstantTerm.isRightFinite`, with `Subgroup.range_zpowersHom`). Its positive part
at `cⁿ` is the positive part at `n` of `s(k) = f_P(cᵏ)` (`positivePart_mul_apply_of_isRightFinite`
and `isRightFinite_restrictAlong`, module `WeakPartRecurrence`). For large `k`,
`f_P(cᵏ) = δ^{1/2}(cᵏ)⁻¹ f(cᵏ)` (`HasDynamicConstantTerm.isDynamicConstantTerm` at the point
`1`), and `δ^{1/2}(cᵏ) = δ^{1/2}(c)ᵏ` (`dynamicHalfModulus_pow`). So `s` satisfies the
hypothesis.

`exists_componentCoefficient_positivePart_bound`.

1. The quotient `P \ G` of the component, the unitary unramified characters and the
   discrete-series orbit are compact. The representations `I(A)` and `I(A^∨)` induced from the
   points `A` of the unitary orbit are admissible.
2. `inducedJacquetTemperedExponentBound` (module
   `RationalSemistandardInducedJacquetTemperedExponents`) gives `r₀ < 1` such that every central
   exponent `χ` of the normalized Jacquet module along `U'` of `I(A)` or `I(A^∨)`, at every `A`,
   satisfies `|χ(z)| ≤ 1`, and `|χ(z)| ≤ r₀` when `|χ(z)| < 1`.
3. By `normalized_compression_eigenvalue_pred` (module `ProductInducedOrbitPositivePartBound`)
   with the predicate `‖v‖ ≤ 1 ∧ (‖v‖ < 1 → ‖v‖ ≤ max r₀ 0)`, every compression eigenvalue `μ`
   of `z` on `I(A)^H` or `I(A^∨)^H` satisfies it after multiplication by `δ_{U'}(z)^{-1/2}`,
   whose modulus is `c₀⁻¹` (`norm_closedInverseHalfCharacter`). By `norm_le_of_norm_inv_mul_le`,
   `‖μ‖ ≤ c₀`, and `‖μ‖ ≤ c₀ max(r₀, 0)` when `‖μ‖ < c₀`.
4. `Plancherel.exists_unitaryOrbitCoefficient_positivePart_bound` (module
   `ProductInducedOrbitPositivePartBound`), with `θ = max(r₀, 0)`, gives `N₀`, `B` and `r`.
   The bound is stated with `max B 0`.

The primed form rewrites the modulus with `semistandardUnipotentModulus_apply` and applies the
first form.

`oppositePositiveConstantTermDecay`.

1. `dynamic_oppositeIwahoriContractionBasis_cocharPoint` gives an Iwahori contraction basis for
   `U(χ)`, `Z(χ)` and `U(χ⁻¹)` at `χ(τ)`. The presentation identifies `levi q` with the
   rational points of the centralizer `Z(χ)` and `radical q` with those of `U(χ)`
   (`levi_eq`, `radical_eq`). This gives `HasIwahoriContractionBasis (radical q) (levi q) Ū'`.
2. `z = χ(τ)` is central in `levi q`, because `χ(τ)` commutes with the points of `Z(χ)`
   (`commute_cocharPoint`).
3. `exists_componentCoefficient_positivePart_bound'` applied to `z`, `H`, `w` gives
   `N₀`, `B`, `r`; these are the `N`, `A`, `r` of the statement.
4. For `n ≥ N₀` and `ω`, unfold `oppositePositiveConstantTerm` and apply
   `norm_positivePart_dynamicConstantTerm_le` to `χ⁻¹`, `τ` and `f = E(Tⁿ w)_ω`. Its hypothesis
   follows from step 3. The half modulus of `χ⁻¹(τ)` is `δ_{U'}(a)^{1/2}`
   (`oppositeHalfModulus_dynamicCocharPoint`), and `χ⁻¹(τ)ᵏ = (aᵏ)⁻¹` in `G(F)`
   (`coe_dynamicCocharPoint_inverse_pow`). Both are in module
   `RationalSemistandardWavePacketWeakIntegralReduction`.

## Relation to the source

Waldspurger proves (4) on pp. 308–309 from Lemmas VI.2.2 and VI.2.3 and the estimate II.1.1 of
the function `Ξ`. His bound has the factor `(1 + σ(aⁿ))^d e^{-ε|H_0(aⁿ)|}` in place of `rⁿ`.
The Lean proof takes a spectral route instead. Fix `n` and an orbit point `ω`. Let `T₁`, `T₂`
be the compressions of `a` in the two factors on the finite-dimensional space of fixed
vectors of `H × H` in the fiber, `F` the value of `w` at a representative of `ω`, `ℓ` the coefficient
functional, and `c₀ = δ_{U'}(a)^{1/2}`. The coefficient `E(Tⁿ w)_ω(a⁻ᵏ)` is `ℓ(T₂ᵏ T₁ⁿ F)`.
For large `k`, the normalized constant term along `P̄'` at `a⁻ᵏ` is
`c₀⁻ᵏ ℓ(T₂ᵏ T₁ⁿ F) = ℓ((c₀⁻¹ T₂)ᵏ T₁ⁿ F)`. This is the display just before (3) on p. 307,
`(E ψ_n)(a⁻ⁿ) = δ_{P̄'}(a)^{-n/2} (E ψ_n)_{P̄'}(a⁻ⁿ)`, with `δ_{P̄'}(a) = δ_{P'}(a)⁻¹`. It
comes from Proposition I.4.3 (p. 245) and the normalization of Proposition I.6.2
(pp. 249–250). The positive part (`φ⁺ = φ - φʷ`, §VI.2, p. 299) is then the component on the
eigenvalues of the normalized operator `c₀⁻¹ T₂` of modulus `≠ 1`, that is, on the eigenvalues of
`T₂` of modulus `≠ c₀`. The eigenvalues of `T₂` of modulus `c₀` become eigenvalues of modulus
one of `c₀⁻¹ T₂` and give the weak part. The non-strict bound on central
exponents for the tempered induced representations then gives geometric decay, uniformly on
the compact orbit. The modules `SpectralStablePartDecay`, `SpectralPositivePartIdentification`
and `SpectralPositivePartDecay` hold the linear algebra, and `ProductInducedOrbitPositivePartBound`
holds the orbit-uniform estimate.
