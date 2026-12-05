# Howe factorization of principal units in tame extensions

`Langlands.BaseChange.TamePrincipalHoweFactorization` proves
`tamePrincipalHoweFactorization : TamePrincipalHoweFactorizationStatement` (universes `uF` of
`F` and `uE` of `K`). This is the factorization `γ = η (1 + δ γ')` of Waldspurger VII 4. Let
`K/F` be a finite extension whose ramification index is prime to the residue characteristic, and
let `γ ∈ 𝔬_K` satisfy `γ ≡ 1` modulo `𝔭_K` and `γ ∉ F`. Then `γ` is the product of an element
`η ≡ 1` of `𝒪_F` and `1 + δ γ'`. Here `γ'` is a principal unit of `𝔬_K`, and `δ ∉ F` is
minimal over `F` in the sense of Bushnell–Kutzko (1.4.14), as a generator of `F(δ)`.

## Setting

- `F` is a non-archimedean local field (`IsNonarchimedeanLocalField F`) with valuation ring
  `𝒪[F]` and maximal ideal `𝓂[F]`. `K` is a finite extension of `F` (`FiniteDimensional F K`).
- `subfieldIntegers F K` is the integral closure `𝔬_K` of `𝒪[F]` in `K`,
  `subfieldMaximalIdeal F K` is its maximal ideal `𝔭_K`, and `subfieldRamificationIndex F K` is
  the ramification index `e(K/F)`. The hypothesis
  `IsUnit ((subfieldRamificationIndex F K : ℕ) : 𝒪[F])` says that `e(K/F)` is prime to the
  residue characteristic, i.e. `K/F` is tamely ramified.
- `IsMinimalOver F E β` is the Library's minimality of Bushnell–Kutzko (1.4.14). It says that
  `β` generates `E` as an `F`-algebra, that `ν = v_E(β)` is prime to `e(E/F)`, and that for a
  generator `π` of `𝓂[F]` the residue class of `π^{-ν} β^{e(E/F)} ∈ 𝔬_E` generates the residue
  ring `𝔬_E/𝔭_E` as an `𝒪[F]`-algebra.
- For `δ ∈ K`, `F⟮δ⟯` is the intermediate field `F(δ)`, and `AdjoinSimple.gen F δ` is `δ`
  viewed as an element of `F(δ)`. `F⟮δ⟯ ≠ ⊥` says `F(δ) ≠ F`.

## Statement

`TamePrincipalHoweFactorizationStatement` says the following. Let `F` be a non-archimedean
local field and `K/F` a finite extension with `e(K/F)` invertible in `𝒪[F]`. Let `γ ∈ 𝔬_K`
satisfy `γ - 1 ∈ 𝔭_K`, and suppose `γ` is not in the image of `F`. Then there are
`η ∈ 𝒪[F]` and `δ, γ' ∈ K^×` such that

1. `η - 1 ∈ 𝓂[F]`;
2. `γ = η (1 + δ γ')`;
3. `γ' = y` for some `y ∈ 𝔬_K` with `y - 1 ∈ 𝔭_K`;
4. `F(δ) ≠ F`;
5. `IsMinimalOver F F⟮δ⟯ (AdjoinSimple.gen F δ)`.

The same conclusion is the theorem `exists_principalHoweFactorization`.

## Proof

Fix a prime element `ϖ` of `𝔬_K`, so that `𝔭_K = ϖ 𝔬_K`.

**Elements of `F` in `𝔬_K`.** `coe_algebraMap_integers` identifies the image of `x ∈ 𝒪[F]` in
`𝔬_K ⊆ K` with its image under `F → K`. If `c ∈ F` and its image in `K` is integral over `𝒪[F]`,
then `c` is integral over `𝒪[F]`, because `F → K` is injective. Mathlib's
`Valuation.Integers.mem_of_integral` then gives `c ∈ 𝒪[F]` (`exists_eq_of_algebraMap_mem`).

**Bounded approximation.** `exists_not_pow_dvd_sub`: if `γ ∈ 𝔬_K` is not in `F`, there is `B`
such that `ϖ^B` divides no difference `γ - x` with `x ∈ 𝒪[F]`. Choose an `F`-linear functional
`l : K → F` with `l(1) = 1` (`exists_linearMap_apply_one`, from Mathlib's
`Module.forall_dual_apply_eq_zero_iff`). Then `l(c) = c` for `c ∈ F`. The Library's
`exists_common_denominator` gives `s ≠ 0` in `𝒪[F]` with `s l(z) ∈ 𝒪[F]` for all `z ∈ 𝔬_K`. The
element `a = s γ - s l(γ)` lies in `𝔬_K`. It is nonzero, since `s ≠ 0` and `γ ≠ l(γ) ∈ F`.

Let `π_F` be a prime element of `𝒪[F]`. Its image in `𝔬_K` is not a unit, so only finitely many
powers of it divide `a` (Mathlib's `FiniteMultiplicity.of_not_isUnit`): say
`π_F^{N+1} ∤ a`. Take `B = e(K/F) (N + 1)`. Since `π_F = v ϖ^{e(K/F)}` with `v` a unit (the
Library's `baseUniformizer_factorization`), `ϖ^B ∣ γ - x` gives `γ - x = π_F^{N+1} w'` with
`w' ∈ 𝔬_K`. Applying `l` gives `l(γ) - x = π_F^{N+1} l(w')`. Hence
`a = π_F^{N+1} (s w' - s l(w'))`, where `s l(w') ∈ 𝒪[F]`. This contradicts `π_F^{N+1} ∤ a`.

**Best approximation.** `exists_best_approximation`: suppose moreover `ϖ ∣ γ - 1`. Then there
are `k ≥ 1` and `η ∈ 𝒪[F]` with `ϖ^k ∣ γ - η`, such that `ϖ^{k+1}` divides no difference
`γ - x` with `x ∈ 𝒪[F]`. Let `P(j)` say that `ϖ^j ∣ γ - x` for some `x ∈ 𝒪[F]`. Then `P(1)`
holds with `x = 1`, and `P(B)` fails, so `B ≥ 1`. Take `k = Nat.findGreatest P B`, the largest
`j ≤ B` with `P(j)`. If `k + 1 ≤ B`, then `P(k + 1)` fails by maximality. Otherwise `B ≤ k + 1`,
and `ϖ^{k+1} ∣ γ - x` would give `ϖ^B ∣ γ - x`.

**The factorization.** Let `k` and `η` be as above.

- `η ≡ 1`. Both `γ - 1` and `γ - η` are divisible by `ϖ`, so the image of `η - 1` in `𝔬_K` lies
  in `𝔭_K`. If `η - 1` were a unit of `𝒪[F]`, its image would be a unit. Hence
  `η - 1 ∈ 𝓂[F]`, and `η` is a unit (the Library's
  `Langlands.Geometry.Building.isUnit_of_sub_one_mem_maximalIdeal`).
- `γ = η (1 + δ γ')`. Put `β = γ / η - 1`. It is nonzero, since `γ ∉ F`. The Howe factorization
  `exists_howeFactorization` of `Langlands.BaseChange.TameHoweFactorization` writes
  `β = δ γ'`, where `γ' = y` with `y - 1 ∈ 𝔭_K` and `δ` is minimal over `F` as a generator of
  `F(δ)`. This gives conditions 2, 3 and 5.
- `F(δ) ≠ F`. Suppose `δ = c ∈ F`. Since `y` is a unit, `c = (γ - η) η^{-1} y^{-1}` lies in
  `𝔬_K`, so `c ∈ 𝒪[F]`. Put `x = η (1 + c) ∈ 𝒪[F]`. From `γ = η (1 + c y)` we get
  `γ - x = η c (y - 1) = (γ - η) y^{-1} (y - 1)`. This is divisible by `ϖ^k · ϖ = ϖ^{k+1}`,
  which contradicts the choice of `k`.

## Relation to the source

Waldspurger (VII 4) takes a `G`-regular elliptic element `γ` such that `F(γ)/F` is tamely
ramified. He assumes `γ ≡ 1 mod ϖ_{F(γ)} 𝒪_{F(γ)}` and `n > 1`. He then states that there are
`η ∈ F^×` and `δ, γ' ∈ F(γ)^×` with (i) `γ = η (1 + δ γ')`, (ii) `η ≡ 1 mod ϖ_F 𝒪_F` and
`γ' ≡ 1 mod ϖ_{F(γ)} 𝒪_{F(γ)}`, and (iii) `F' = F(δ) ≠ F` and `δ` is `F'/F`-cuspidal. He gives
no proof. For `F'/F`-cuspidal elements (VI 2), `gcd(v_{F'}(δ), e) = 1` and the reduction of
`ϖ_F^{-v_{F'}(δ)} δ^e` generates the residue field of `F'` over that of `F`. Since `δ` generates
`F'`, this is the Library's `IsMinimalOver`.

There `γ` generates `F(γ)`, which has degree `n` over `F`, so `n > 1` means `γ ∉ F`. The Lean
statement takes for `K` any finite extension of `F` with `e(K/F)` prime to the residue
characteristic. It applies to every `γ ∈ 𝔬_K` with `γ ≡ 1` and `γ ∉ F`; for `K = F(γ)` this is
VII 4. The statement takes `η ∈ 𝒪[F]` with `η - 1 ∈ 𝓂[F]`, which is condition (ii) for `η`;
such an `η` is a unit. Waldspurger also notes that `F'` and `v_{F'}(δ)` are uniquely
determined. The module does not prove this uniqueness.

## Sources

- J.-L. Waldspurger, *Sur les intégrales orbitales tordues pour les groupes linéaires: un lemme
  fondamental*, Canad. J. Math. 43 (1991), 852–896, <https://doi.org/10.4153/CJM-1991-049-5>:
  VI 2 (definition of `F'/F`-cuspidal elements, printed p. 883) and VII 4 (the factorization
  `γ = η (1 + δ γ')` with conditions (i)–(iii), printed p. 889).
- C. J. Bushnell and P. C. Kutzko, *The admissible dual of GL(N) via compact open subgroups*,
  Annals of Mathematics Studies 129, Princeton University Press, 1993: definition (1.4.14) of
  minimal elements, printed p. 41.
