# The `𝔞`-height of the decomposition `G = K · Z_G(A) N`

Let `R` be a linear real reductive group with maximal compact subgroup `K`, and `P` a parabolic
pair with split part `𝔞`, Levi subgroup `L = Z_G(A)`, zero Levi subgroup `M` and inducing
subgroup `S = L N`. Every `s ∈ S` has an `L`-component (`ParabolicPair.inducingLevi`) and every
`l ∈ L` an `𝔞`-coordinate (`ParabolicPair.splitCoord`, with `l ∈ M · exp(splitCoord l)`). Every
`g ∈ G` factors as `g = k s` with `k ∈ K` and `s ∈ S` (`ParabolicPair.inducingPart`).

## Definition

`ParabolicPair.iwasawaHeight g ∈ 𝔞` is the `𝔞`-coordinate of the `L`-component of the
`S`-factor of `g`. For a minimal parabolic pair (`S = M A N`) this is the `𝔞`-component `H(g)`
of the Iwasawa decomposition `g = k · m · exp H(g) · n`. Wallach (*Real Reductive Groups I*,
§5.3) uses the opposite order `g = n(g) a(g) m(g) k(g)`; the two are related by
`exp H(g) = a(g⁻¹)⁻¹`.

## Results

- `ParabolicPair.splitCoord_inducingLevi_eq`: if `k s = k' s'` with `k, k' ∈ K` and
  `s, s' ∈ S`, then `s` and `s'` have the same `𝔞`-coordinate, so the height does not depend on
  the factorization (`ParabolicPair.iwasawaHeight_eq`).
- `ParabolicPair.iwasawaHeight_mul_inducing`: `H(g s) = H(g) + H_s` for `s ∈ S`, and
  `ParabolicPair.iwasawaHeight_mul_splitPartExp`: `H(g · exp H) = H(g) + H` for `H ∈ 𝔞`.
- `ParabolicPair.iwasawaHeight_compact_mul`: `H(k g) = H(g)` for `k ∈ K`;
  `ParabolicPair.iwasawaHeight_compact`, `ParabolicPair.iwasawaHeight_one`: `H = 0` on `K`.
- `ParabolicPair.iwasawaHeight_inducing`: on `S` the height is the `𝔞`-coordinate.
- `ParabolicPair.iwasawaHeight_conj_splitPartExp`:
  `H(exp H · g · exp(-H)) = H(exp H · g) - H`.
- `ParabolicPair.continuous_iwasawaHeight`: the height is continuous.
- Auxiliary: `ParabolicPair.inducingLevi_of_mem_leviSubgroup`,
  `ParabolicPair.splitCoord_inducingLevi_eq_zero_of_mem` (the coordinate vanishes on `M`),
  `ParabolicPair.splitCoord_inducingLevi_splitPartExp` and
  `ParabolicPair.splitCoord_inducingLevi_splitPartExp_mul` (the coordinate of
  `exp H · n`, `n ∈ N`, is `H`).

## Proofs

Independence: if `k s = k' s'`, then `m = k'⁻¹ k = s' s⁻¹` lies in `K ∩ S`, which is contained
in `M` (`ParabolicPair.mem_zeroLeviSubgroup_of_mem_inducing`); so `s' = m s`, the
`L`-component map is a homomorphism and the `𝔞`-coordinate is additive and vanishes on `M`.
The transformation rules follow from the factorizations `g s = k (s₀ s)` and `k g = (k k₀) s₀`.
Continuity: the multiplication map `K × S → G` is a quotient map
(`ParabolicPair.isQuotientMap_compact_mul_inducing`), and on `K × S` the height is the
continuous function `(k, s) ↦ splitCoord (inducingLevi s)`.
