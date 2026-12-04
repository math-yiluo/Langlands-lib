# Gamma orders at zero for components of unitary supercuspidal inductions

Let `F` be a p-adic field with additive character `ψ` and self-dual Haar
measure `ν`. Let `A₁, …, A_k` and `B₁, …, B_l` be unitarizable supercuspidal
representations of `GL_{m_i+1}(F)` and `GL_{n_j+1}(F)`. Let `π` be an
irreducible component of the normalized product `A₁ × ⋯ × A_k` and `σ` one of
`B₁ × ⋯ × B_l`. The theorem `unitarySupportPairGammaOrder` states that if `G`
is the symmetric Rankin–Selberg gamma factor of `(π, σ)`, then the order at
`s = 0` of the spectral function of `G` is the number of block pairs `(i, j)`
with `A_i` isomorphic to the contragredient of `B_j`. This includes equality
of ranks (`IsRankContragredient`).

Mathematically, the gamma factor of a component is the product of the gamma
factors of the block pairs, by the multiplicativity of gamma factors
(Jacquet–Piatetski-Shapiro–Shalika (1983), Theorem (3.1)). For one block
pair, `γ(s, A_i × B_j, ψ)` equals `ε` times `L(1 − s, A_i^∨ × B_j^∨)` divided
by `L(s, A_i × B_j)`. Its order at `s = 0` is the order of the pole of
`L(s, A_i × B_j)` at `0` minus the order of the pole of
`L(1 − s, A_i^∨ × B_j^∨)` at `0`. These L-factors are given by
Jacquet–Piatetski-Shapiro–Shalika (1983), Proposition (8.1)(i)–(ii), printed
p. 443: `L(s, A_i × B_j) = 1` for blocks of different ranks, and for blocks of
equal rank `L(s, A_i × B_j) = ∏ (1 − a q^(−s))^(−1)` over the `a = q^(−u)` with
`A_i ⊗ |det|^(−u) ≅ B_j^∨`. The printed condition omits the contragredient on
`B_j`; the condition with the contragredient is the form stated by Henniart
(2002), §3.3, printed p. 598, and it is the one used here. For unitary blocks
`A_i ⊗ |det|^(−u) ≅ B_j^∨` forces `|q^(−u)| = 1`. So `L(s, A_i × B_j)` has a
pole at `s = 0` (where `q^(−u) = 1`) exactly when `A_i ≅ B_j^∨`, and the pole
is then simple. The reflected factor `L(1 − s, A_i^∨ × B_j^∨)` has its poles
on `Re s = 1`, so it is regular at `s = 0`. The block order is therefore `1`
or `0` as `A_i ≅ B_j^∨` or not. Summing over `(i, j)` gives the count.

## Proof

1. Supercuspidal representations are generic and of Whittaker type
   (`SupercuspidalLFactorCharacterization.isGeneric_of_isSupercuspidal`,
   `isOfWhittakerType_of_isGeneric`). Gamma multiplicativity in both block
   families (`TemperedLFactorGamma.gamma_doubleProduct`) gives block factors
   `H i j` whose product is a gamma factor of the two normalized products.
   `componentFactorComparison` identifies it with `G`, since `π` and `σ` are
   components of the products.

2. Each `H i j` is the generic symmetric gamma factor, which is the rational
   gamma expression `rationalGammaExpression` in the block L-polynomial
   `Q i j`, the dual L-polynomial `QD i j` and the epsilon data. Both
   polynomials have constant coefficient `1`, so they are nonzero. The
   product of the expressions is the expression of the products
   (`rationalGammaExpression_prod`).

3. `meromorphicOrderAt_rationalGammaExpression` gives the order at `s = 0`
   as the root multiplicity of the L-polynomial at the spectral point of `0`
   minus that of the dual L-polynomial at the spectral point of `1 − 0`.
   For a single block pair, the published
   `unitarySupercuspidalPairGammaOrder` gives the order `1` or `0` according
   to `IsRankContragredient`, so this difference is the indicator.

4. The helper `rootMultiplicity_finsetProd` states that the root
   multiplicity of a finite product of nonzero polynomials is the sum of the
   multiplicities. Applying it to both products turns the total order into
   the sum over `(i, j)` of the differences, which is the stated count.
