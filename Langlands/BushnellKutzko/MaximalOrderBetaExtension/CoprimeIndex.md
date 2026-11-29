# The index of `(J ∩ U) J¹` in `J(β, 𝔄)` is prime to `p`

Let `[𝔄, n, 0, β]` be a simple stratum in `A = End_F(V)`, with `J = J(β, 𝔄)`, `J¹ = J¹(β, 𝔄)`,
`B = End_{F[β]}(V)`, `𝔅 = 𝔄 ∩ B`, `U(𝔅)` its unit group (the Library's
`relativeUnitFiltration S.chain S.b 0`), `𝔓 = 𝔓(𝔄)` (the Library's `S.chain.endFiltration 1`)
and `p` the residue characteristic of `F` (`ringChar (IsLocalRing.ResidueField 𝒪[F])`). Let
`(ε, t)` be a line decomposition (`IsLineDecomposition S hε t`, module
`Langlands.BushnellKutzko.MaximalOrderLineIdempotents`), and let `U = upperUnipotent hε` be the
block upper unipotent subgroup of `ε`: the units `g` with `ε i (g - 1) ε j = 0` whenever
`j ≤ i`. A line decomposition exists for a pure stratum whose lattice chain has period
`e(F[β]|F)`, that is, when `𝔅` is a maximal hereditary `𝔬_{F[β]}`-order
(`Stratum.exists_isLineDecomposition`).

For subgroups `H` and `Z`, the product `H Z` on this page denotes the subgroup `H ⊔ Z` that they
generate, as in the Lean statements. When `H` normalizes `Z`, this subgroup is the product set;
this applies to `H = U(𝔅) ∩ U` and `H = J ∩ U` with `Z = J¹`, since both lie in `J`, which
normalizes `J¹` (see the proof of `simpleJGroup_one_relIndex_ne_zero` below).

The module proves that `[J : (J ∩ U) J¹]` is prime to `p`. This is the `coprime` field of the line
data of module `Langlands.BushnellKutzko.MaximalOrderBetaExtension.Assembly`.

## Definitions

For a ring `A`, idempotents `ε : Fin n → A` and an additive subgroup `I` of `A`:

- `IsUpperMod I ε x`: `x` is block upper triangular modulo `I`, that is, `ε i x ε j ∈ I` whenever
  `j < i`.
- `IsStrictUpperMod I ε x`: `x` is strictly block upper triangular modulo `I`, that is,
  `ε i x ε j ∈ I` whenever `j ≤ i`.

## Results

Group theory (section `Criterion`):

- `index_sup_coprime_of_pow_mem`: let `Z` be a normal subgroup of finite index of a group `K`, `p`
  a prime, and `H` a subgroup each of whose elements has some power `h ^ (p ^ m)` in `Z`. Let `B`
  be a subset with `K = B Z`, and `e` a natural number prime to `p` such that `b ^ e ∈ H Z` for
  every `b ∈ B` normalizing `H Z`. Then `[K : H Z]` is prime to `p`.
- `relIndex_sup_coprime_of_pow_mem`: the same statement for subgroups `Z, H, B` of a subgroup `K`
  of an ambient group, with `K` normalizing `Z` and `[K : Z]` finite. Normalizing `H Z` is stated
  as `b y b⁻¹ ∈ H Z` and `b⁻¹ y b ∈ H Z` for all `y ∈ H Z`, and the conclusion is
  `((H ⊔ Z).relIndex K).Coprime p`.

Block congruences (section `BlockCongruence`), for a complete family `ε` of orthogonal idempotents,
a subring `O` containing every `ε i`, and an additive subgroup `I` with `O I ⊆ I` and `I O ⊆ I`:

- `corner_mem`, `block_mul_eq_sum` (`ε i (x y) ε j = ∑_k (ε i x ε k)(ε k y ε j)`),
  `isUpperMod_one`.
- `IsUpperMod.mul`, `IsUpperMod.pow`: products and powers of elements of `O` that are block upper
  triangular modulo `I` are block upper triangular modulo `I`.
- `corner_mul_sub_mem`, `corner_pow_sub_mem`: for such elements, modulo `I` the diagonal block
  `ε k (x y) ε k` is `(ε k x ε k)(ε k y ε k)`, and `ε k x ^ (m + 1) ε k` is `(ε k x ε k) ^ (m + 1)`.
- `isStrictUpperMod_sub_one`: if `w` is block upper triangular modulo `I` and
  `ε k w ε k - ε k ∈ I` for every `k`, then `w - 1` is strictly block upper triangular modulo `I`.
- `exists_upperUnipotent_mul_sub_one_mem`: a unit `w ∈ O` with `w - 1` strictly block upper
  triangular modulo `I` is a product `h z` with `h, h⁻¹ ∈ O`, `h - 1` strictly block upper
  triangular (`UpperFrom ε 1`), and `z - 1 ∈ I`.
- `isUpperMod_of_conj_matrixUnit`: let `e` be matrix units in `O` with diagonal `ε`
  (`IsMatrixUnits ε e`), and `b` a unit with `b, b⁻¹ ∈ O` such that `b e a c b⁻¹` is strictly
  block upper triangular modulo `I` for all `a < c`. Then `b` is block upper triangular
  modulo `I`.

Strata (section `Concrete`):

- `smul_mem_endFiltration_add_one`: for `c ∈ 𝔭_F`, `c 𝔓^k ⊆ 𝔓^{k+1}`.
- `unitFiltration_one_relIndex_ne_zero`: `[U(𝔄) : U¹(𝔄)]` is finite.
- `centralizerOrder_mul_mem`: `𝔅 𝔓 ⊆ 𝔓` and `𝔓 𝔅 ⊆ 𝔓`.
- `pow_prime_pow_mem_relativeUnitFiltration_one`: for `h ∈ U(𝔅) ∩ U` with `R` blocks and a prime
  `p ∈ 𝔭_F`, `h ^ (p ^ R) ∈ U¹(𝔅)`.
- `simpleJGroup_one_relIndex_ne_zero`: `[J : J¹]` is finite.
- `exists_relativeUnitFiltration_inv_mul_mem`: every `g ∈ J` has some `b ∈ U(𝔅)` with
  `g⁻¹ b ∈ J¹`.
- `isStrictUpperMod_sub_one_of_mem`: for `y ∈ (U(𝔅) ∩ U) J¹`, `y - 1` is strictly block upper
  triangular modulo `𝔓`.
- `isUpperMod_of_conj_mem`: an element `b ∈ U(𝔅)` with `b y b⁻¹ ∈ (U(𝔅) ∩ U) J¹` for every
  `y ∈ (U(𝔅) ∩ U) J¹` is block upper triangular modulo `𝔓`.
- `pow_mem_of_isUpperMod` (for any stratum `S` with a line decomposition; the simple-stratum
  hypotheses are not used): let `e > 0` be such that `(ε k x ε k) ^ e = ε k + t z` for some
  `z ∈ 𝔅` whenever `x, y ∈ 𝔅` and `(ε k x ε k) y = ε k`. If `b ∈ U(𝔅)` and `b⁻¹` are block upper
  triangular modulo `𝔓`, then `b ^ e ∈ (U(𝔅) ∩ U) J¹`.
- `IsLineDecomposition.coprime_relIndex hr hs q hL`: for a simple stratum with `S.r = 0` and a
  line decomposition `hL`, `(((J ⊓ U) ⊔ J¹).relIndex J).Coprime p`, that is, `[J : (J ∩ U) J¹]`
  is prime to `p`.

## Proofs

`index_sup_coprime_of_pow_mem`: let `f : K → K/Z` be the quotient map and `Y = f(H)`, so that
`f⁻¹(Y) = H Z`. Every element of `Y` has `p`-power order, so `Y` is a `p`-subgroup of the finite
group `K/Z`. By `Sylow.card_quotient_normalizer_modEq_card_quotient`, `[N(Y) : Y] ≡ [K/Z : Y]`
modulo `p`, where `N(Y)` is the normalizer of `Y` in `K/Z`. An element of `N(Y)` is `f(b)` for
some `b ∈ B`. This `b` normalizes `H Z = f⁻¹(Y)`, so `b ^ e ∈ H Z` and `f(b) ^ e ∈ Y`. Hence
every element of `N(Y)/Y` has order dividing `e`, and by Cauchy's theorem
(`exists_prime_orderOf_dvd_card'`) `p` does not divide `[N(Y) : Y]`. So `p` does not divide `[K/Z : Y] = [K : H Z]`.
`relIndex_sup_coprime_of_pow_mem` applies this inside `↥K` to `Z.subgroupOf K`, `H.subgroupOf K`
and the elements of `K` lying in `B`, using
`(H ⊔ Z).subgroupOf K = H.subgroupOf K ⊔ Z.subgroupOf K`.

`exists_upperUnipotent_mul_sub_one_mem`: let `N` be the strictly upper part
`∑_{i < j} ε i (w - 1) ε j` of `w - 1`, and `h = 1 + N`. Since `N` is strictly block upper
triangular, `N ^ n = 0`, and `h` is a unit with inverse `∑_{k < n} (-N) ^ k ∈ O`. The remaining
blocks of `w - 1` lie in `I`, so `w - h = (w - 1) - N ∈ I` and
`h⁻¹ w - 1 = h⁻¹ (w - h) ∈ I`.

`isUpperMod_of_conj_matrixUnit`: we show `ε l b ε a ∈ I` for all `a < l` by descending
induction on `a`. Put `c = a + 1 ≤ l` and `X = b e a c b⁻¹`. Then `b ε a = X b e c a` and
`ε l b ε a = ∑_k (ε l X ε k)(ε k b ε c) e c a`. For `k ≤ l` the block `ε l X ε k` lies in `I`
because `X` is strictly block upper triangular modulo `I`. For `k > l` we have `k > c`, and
`ε k b ε c ∈ I` by the induction hypothesis at `c > a`.

`pow_prime_pow_mem_relativeUnitFiltration_one`: `x = h - 1 ∈ 𝔅` is strictly block upper
triangular, so `x ^ R = 0`. By the binomial theorem `h ^ (p ^ R) - 1` is the sum of the terms
`C(p ^ R, i) x ^ i`, `0 < i ≤ p ^ R`. For `i < p ^ R` the coefficient is divisible by `p ∈ 𝔭_F`,
so the term lies in `𝔓` by `smul_mem_endFiltration_add_one`; for `i = p ^ R ≥ R` it is `0`.

`unitFiltration_one_relIndex_ne_zero`: the map `g ↦ g + 𝔓` from `U(𝔄)` to the finite quotient
`𝔄/𝔓` (`finite_endFiltrationQuotient`) takes the same value on `g` and `h` exactly when
`g⁻¹ h - 1 ∈ 𝔓`, that is, `g⁻¹ h ∈ U¹(𝔄)`. So it induces an injection of `U(𝔄)/U¹(𝔄)` into
`𝔄/𝔓`.

`simpleJGroup_one_relIndex_ne_zero` and `exists_relativeUnitFiltration_inv_mul_mem` use the
Library facts that `J = U(𝔅) J¹` (`SplitTypeJacquet.simpleJ_eq_sup`), that `U(𝔅)` normalizes `J¹`
(`SplitTypeJacquet.relativeUnits_le_normalizer_simpleJOne`) and that `U(𝔅) ∩ U¹(𝔄) ⊆ J¹`
(`SplitTypeJacquet.relativeUnitFiltration_one_le_simpleJOne`). Hence `J` normalizes `J¹`,
`[J : J¹] = [U(𝔅) : U(𝔅) ∩ J¹]`, and this index divides `[U(𝔅) : U(𝔅) ∩ U¹(𝔄)]`. The latter is
finite because `U(𝔅) ≤ U(𝔄)` and `[U(𝔄) : U¹(𝔄)]` is finite.

`isStrictUpperMod_sub_one_of_mem`: since `U(𝔅)` normalizes `J¹`, an element of `(U(𝔅) ∩ U) J¹`
is `h j` with `h ∈ U(𝔅) ∩ U` and `j ∈ J¹ ⊆ U¹(𝔄)`. Then `h j - 1 = (h - 1) + h (j - 1)`. The
first term has zero blocks on and below the diagonal, and `h (j - 1) ∈ 𝔓`.

`isUpperMod_of_conj_mem`: the line decomposition provides matrix units `e a c ∈ 𝔅` with
diagonal `ε`. For `a < c`, `1 + e a c` lies in `U(𝔅) ∩ U` (its inverse is `1 - e a c`), so
`b (1 + e a c) b⁻¹ ∈ (U(𝔅) ∩ U) J¹`. By `isStrictUpperMod_sub_one_of_mem`,
`b (1 + e a c) b⁻¹ - 1 = b e a c b⁻¹` is strictly block upper triangular modulo `𝔓`, and
`isUpperMod_of_conj_matrixUnit` applies with `O = 𝔅` and `I = 𝔓`.

`pow_mem_of_isUpperMod`: since `b` and `b⁻¹` are block upper triangular modulo `𝔓`, the diagonal
blocks of `b b⁻¹ = 1` give `π = (ε k b ε k)(ε k b⁻¹ ε k) - ε k ∈ 𝔓 ∩ B`. The unit `u = 1 + π`
lies in `U¹(𝔄)` (`LatticeChain.exists_mem_unitFiltration`) and commutes with `β`, so
`u⁻¹ ∈ 𝔅`, and `(ε k b ε k)(ε k b⁻¹ ε k) = ε k u`. Thus `y = (ε k b⁻¹ ε k) u⁻¹ ∈ 𝔅` satisfies
`(ε k b ε k) y = ε k`, and the hypothesis gives `(ε k b ε k) ^ e = ε k + t z`. By
`corner_pow_sub_mem`, `ε k b ^ e ε k ≡ (ε k b ε k) ^ e` modulo `𝔓`, and `t z ∈ 𝔓` because
`t ∈ 𝔓 ∩ B`. So `ε k b ^ e ε k - ε k ∈ 𝔓` for every `k`. Since `b ^ e` is block upper triangular
modulo `𝔓` (`IsUpperMod.pow`), `b ^ e - 1` is strictly block upper triangular modulo `𝔓`
(`isStrictUpperMod_sub_one`). By `exists_upperUnipotent_mul_sub_one_mem`, `b ^ e = h z` with
`h ∈ U(𝔅) ∩ U` and `z - 1 ∈ 𝔓`. Then `z ∈ U(𝔅) ∩ U¹(𝔄) ⊆ J¹`.

`IsLineDecomposition.coprime_relIndex`: the prime `p` lies in `𝔭_F`. The field `corner_pow` of the
line decomposition gives `e > 0` prime to `p` with the hypothesis of `pow_mem_of_isUpperMod`. Apply
`relIndex_sup_coprime_of_pow_mem` with `K = J`, `Z = J¹`, `H = U(𝔅) ∩ U` and `B = U(𝔅)`:

- `J` normalizes `J¹` and `[J : J¹]` is finite (`simpleJGroup_one_relIndex_ne_zero`);
- for `h ∈ U(𝔅) ∩ U`, `h ^ (p ^ R) ∈ U¹(𝔅) ⊆ J¹`
  (`pow_prime_pow_mem_relativeUnitFiltration_one`);
- `J = U(𝔅) J¹` (`exists_relativeUnitFiltration_inv_mul_mem`);
- if `b ∈ U(𝔅)` normalizes `(U(𝔅) ∩ U) J¹`, then `isUpperMod_of_conj_mem`, applied to `b` and to
  `b⁻¹`, and `pow_mem_of_isUpperMod` give `b ^ e ∈ (U(𝔅) ∩ U) J¹`.

So `[J : (U(𝔅) ∩ U) J¹]` is prime to `p`. Since `U(𝔅) ≤ J`, the subgroup `(U(𝔅) ∩ U) J¹` lies in
`(J ∩ U) J¹`, and `[J : (J ∩ U) J¹]` divides `[J : (U(𝔅) ∩ U) J¹]`.

## Relation to the literature

Bushnell–Kutzko (1993), proof of Proposition (5.2.4), printed p. 168 (PDF p. 180), identify
`J/J¹` with `GL(t, k_E)`, `E = F[β]`, when `𝔅` is maximal, and note that the image of `U¹(𝔅_m)`,
for the minimal hereditary order `𝔅_m` of the chosen basis, is the unipotent radical of a Borel
subgroup. They use that `U¹(𝔅_m) J¹` is a Sylow pro-`p` subgroup of `J`. When `𝔅_m` is the
minimal order of the flag given by the lines of `ε`, `U¹(𝔅_m) = (U(𝔅) ∩ U) U¹(𝔅)`, so
`U¹(𝔅_m) J¹ = (U(𝔅) ∩ U) J¹`, and the result here is the statement that its index in `J` is prime
to `p`. Through the identification, this is the fact that the upper unipotent subgroup of the
finite group `GL(t, k_E)` is a Sylow `p`-subgroup. The module does not construct the isomorphism
`J/J¹ ≅ GL(t, k_E)`. It applies the normalizer criterion `index_sup_coprime_of_pow_mem` directly
in `J`. In the matrix picture, the normalizer computation shows that an element normalizing the
upper unipotent subgroup modulo `J¹` is upper triangular modulo `𝔓`, and its `e`-th power is
unipotent modulo `𝔓`.
