# Proof that the inducing character term is a class function on `MA`

`Langlands.RealReductive.inducingCharacterTermInvariance.{u,v,w} R` proves the published
`InducingCharacterTermInvarianceStatement.{u,v,w} R` for every real reductive group `R`. The
statement is in the module `InducedCartanCharacterReductionStatement`.

Let `P = MAN` be a parabolic pair. Let `Θ_δ` be a regular character function, on `⁰M`, of a
Hilbert representation `δ` of `M`. The term is
`ParabolicPair.inducingCharacterTerm Θ_δ ν z = |D_{MA}(z)|^{1/2} Θ_δ(m) e^{ν(H)}`, where
`H = P.splitCoord z` and `m = z (exp H)⁻¹ = P.zeroLeviPart z`. The proof shows that each factor
takes the same value at `y x y⁻¹` and at `x`. It does not use the hypothesis that `R` has
connected real points.

1. **The guard on `m`.** The term reads `Θ_δ(m)` as `0` when `m ∉ ⁰M`. This never happens,
   because `⁰M = M` (`ParabolicPair.zeroLevi_zeroGroup_eq_top`). So both conditionals reduce to
   `Θ_δ(m)`.
2. **The exponential factor.** `ParabolicPair.splitCoord_mul_mul_inv`, proved in this module,
   states `H(y x y⁻¹) = H(x)`. `P.splitCoord` is a homomorphism into the additive group `𝔞`
   (`splitCoord_mul`), and `H(y) + H(y⁻¹) = H(1) = 0` (`splitCoord_of_mem`).
3. **The discriminant factor.** `D_{MA}(y x y⁻¹) = D_{MA}(x)` by
   `RealReductiveGroup.weylDiscriminant_mul_mul_inv` (module `FullSliceCharacterConjugation`),
   applied to the real reductive group `MA = P.leviGroup`.
4. **The character factor.** If `D_{MA}(x) = 0`, both terms are `0`. Otherwise `x` is regular in
   `MA`, so `P.zeroLeviPart x` is regular in `M` (`ParabolicPair.leviGroup_isRegular_iff`, module
   `LeviWeylDiscriminant`). Because `P.zeroLeviPart` is a homomorphism, the `M`-component of
   `y x y⁻¹` is `m_y m_x m_y⁻¹`, with `m_y = P.zeroLeviPart y` and `m_x = P.zeroLeviPart x`. The
   group `M` has `⁰M = M` and split Lie component `0`
   (`ParabolicPair.zeroLevi_lieSplitComponent_eq_bot`). So
   `RealReductiveGroup.fullSliceCharacter_mul_mul_inv`, applied to `M`, gives
   `Θ_δ(m_y m_x m_y⁻¹) = Θ_δ(m_x)`. This step uses the Borel σ-algebra on
   `P.zeroLeviSubgroup` and on `⁰M`.

The term and its invariance under `MA`-conjugation are those of Knapp (1986), §X.3, (10.20)–(10.26),
printed pp. 347–350.
