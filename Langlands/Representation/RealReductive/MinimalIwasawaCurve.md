# The Iwasawa factorization of a one-parameter subgroup near the identity

Let `P` be a minimal parabolic pair (`ParabolicPair.IsMinimal`) of a linear real reductive group
`G`, with split component `𝔞 = P.splitPart`, nilradical `𝔫 = P.nilradical` and `𝔨` the Lie algebra
of the maximal compact subgroup `K`. This module proves the Iwasawa decomposition
`𝔤 = 𝔨 ⊕ 𝔞 ⊕ 𝔫` of the Lie algebra. It then factors a one-parameter subgroup near the identity
along it: for `W ∈ 𝔤` and `t` near `0`,

`exp (t W) = κ(t) exp (H(t)) η(t)`, with `κ(t) ∈ K`, `H(t) ∈ 𝔞`, `η(t) ∈ N = exp 𝔫`,

and it computes the derivatives of the first two factors at `t = 0`. The decomposition
`𝔤 = 𝔨 + 𝔞 + 𝔫` is the fact that Wallach uses in the proof of Lemma 3.8.2 of *Real Reductive
Groups I* (1988), printed pp. 97–98, to show that the Frobenius map respects the action of `𝔤`.
The factorization is the form of it that the module `MinimalPrincipalSeriesFrobeniusProof` uses
for differentiating functions on `G`.

## Coordinates of the second kind

- `exists_hasFDerivAt_localInverse`: a map `Φ : E → E` of a real Banach space that is analytic
  at `0`, fixes `0` and has derivative the identity at `0` has a right inverse `ψ` near `0`.
  This `ψ` fixes `0`, is continuous at `0` and has derivative the identity at `0`. The proof
  applies the inverse function theorem for strict derivatives
  (`HasStrictFDerivAt.localInverse`).
- `RealReductiveGroup.exists_hasFDerivAt_productChart_inverse`: for a basis `Y` of `𝔤` there is
  `ψ : ℝ^N → ℝ^N` with `ψ 0 = 0` and derivative the identity at `0` such that
  `exp (∑ᵢ zᵢ Yᵢ) = exp (ψ(z)₀ Y₀) ⋯ exp (ψ(z)_{N-1} Y_{N-1})` for `z` near `0`. The right-hand
  side is `R.productChart Y` (module `ProductExpChart`). The local inverse above is applied to
  the transition map `Langlands.LinearLieGroup.prodExpCoord` from coordinates of the second kind
  to logarithmic coordinates (module `Langlands.Geometry.Manifold.LinearLieGroup.ProductCoordinates`),
  which is analytic at `0`, fixes `0` and has derivative the identity there.
- `RealReductiveGroup.productChart_add`, `RealReductiveGroup.productChart_mem`,
  `RealReductiveGroup.productChart_eq_exp_sum`: a product chart along `Fin (m + n)` is the
  product of the charts along the first `m` and the last `n` directions. It lies in every
  subgroup containing its factors. Along pairwise commuting directions it is the exponential of
  the sum.

## The decomposition `𝔤 = 𝔨 ⊕ 𝔞 ⊕ 𝔫`

- `ParabolicPair.leviPLie_le_splitPart` and `ParabolicPair.splitPart_le_leviPLie`: for a minimal
  pair the `†`-fixed part `P.leviPLie` of `𝔩 = Z_𝔤(𝔞)` is `𝔞`. The first inclusion is the
  definition of minimality.
- `ParabolicPair.disjoint_splitPart_nilradical`: `𝔞 ∩ 𝔫 = 0`. The nilradical is the part of `𝔤`
  contracted by conjugation with `q⁻ᵐ`, `q = P.regularUnit`
  (`ParabolicPair.nilradical_eq_lieAlgebra_inf_contractionSpace`). An element of `𝔞` commutes
  with `q`, so its conjugates are constant and tend to `0` only if it is `0`.
- `ParabolicPair.eq_zero_of_add_add_eq_zero`: if `Z + A + N = 0` with `Z ∈ 𝔨`, `A ∈ 𝔞`, `N ∈ 𝔫`,
  then `Z = A = N = 0`. Here `A + N` lies in the complement `P.compactComplement` of `𝔨`
  (module `ParabolicIwasawa`).
- `ParabolicPair.exists_eq_add_add`: every `W ∈ 𝔤` is `Z + A + N` with `Z ∈ 𝔨`, `A ∈ 𝔞`,
  `N ∈ 𝔫`. This follows from `𝔤 = (𝔫 + 𝔩 ∩ 𝔭) + 𝔨`
  (`ParabolicPair.coe_mem_compactComplement_sup`) and `𝔩 ∩ 𝔭 = 𝔞`.
- `ParabolicPair.exists_basis_compact_split_nilradical`: a basis of `𝔤` whose first `p` vectors
  lie in `𝔨`, next `q` in `𝔞` and last `r` in `𝔫`.

## The Iwasawa curve

`ParabolicPair.exists_iwasawaCurve hP W` writes `W = Z + H + N` with `Z ∈ 𝔨`, `H ∈ 𝔞`,
`N ∈ 𝔫`. It gives curves `κ : ℝ → K`, `H(·) : ℝ → 𝔞` and `η : ℝ → N` such that, for `t` near
`0`, `exp (t W) = κ(t) exp (H(t)) η(t)`. Moreover:

- `t ↦ κ(t)⁻¹` is a tangent curve of `K` with tangent vector `1 ⊗ (-Z)`
  (`RealReductiveGroup.IsPairTangent`);
- `H(0) = 0`, and `t ↦ l(H(t))` has derivative `l(H)` at `0` for every real-linear `l : 𝔞 → ℂ`.

The proof takes the coordinates of the second kind `z(t) = ψ(t c)` of `t W` along the adapted
basis, where `c` is the coordinate vector of `W`. Then `z(0) = 0` and `z'(0) = c`. The product
chart splits into three blocks by `productChart_add`:

- `κ(t)` is the product of the `𝔨`-block, and it lies in `K`. In the ambient matrix algebra
  the product of exponentials has derivative `Z` at `0`, the sum of `cᵢ Yᵢ` over the `𝔨`-block
  (`Langlands.LinearLieGroup.hasFDerivAt_prodExpVal_zero`). Differentiating the inverse at `1`
  then gives `-Z` for `κ(t)⁻¹`.
- The `𝔞`-block is `exp (H(t))` with `H(t) = ∑ⱼ z(t)ⱼ Yⱼ` (`productChart_eq_exp_sum`, as `𝔞` is
  abelian), so `H'(0) = H`.
- `η(t)`, the product of the `𝔫`-block, lies in `N` (`productChart_mem`).
