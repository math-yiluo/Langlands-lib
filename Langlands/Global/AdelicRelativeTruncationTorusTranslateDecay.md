# Siegel-set bounds give bounds at translates of positive torus points

Let `G` be a connected reductive group over a number field `F` with a maximal split torus `T`, a
generic cocharacter `ν` (which fixes the minimal standard parabolic subgroup `P_0 = M_0 N_0`), an
Iwasawa compact subgroup `K` of `G(𝔸)` for `P_0`, and the height `H_0 : G(𝔸) → 𝔞_0`. Write
`A_0` for the positive torus (`intrinsicSubgroup F T`, mapped to `G(𝔸)` by `positiveTorusMap`)
and `‖x‖` for the source norm `RepresentationGrowth.adelicSourceNorm` of a matrix representation
`rho` of `G`.

`RelativeTruncationRapidDecayStatement` bounds relative truncations on Siegel sets `S^R(T_1, ω)`
by `B ‖x‖^r e^{−n ∑_{β ∈ Δ_0^R} β(H_0(x))}`. The underlying rapid-decrease property for full
truncation is stated by Arthur 2005, pp. 70–71, Proposition 13.2(a). This module transfers the
root-logarithm bound from Siegel sets to points `a c` with `a ∈ A_0` and `c` in a compact set.
After the transfer, the height factor depends only on a bound `R` for the coordinates of `H_0(a)`.

## Heights

- `height_parabolicRationalImage_mul`: `H_0(δ x) = H_0(x)` for `δ ∈ P_0(F)`. This is
  `IsIwasawaCompact.height_rational_mul` transported along `toA0`.
- `height_positiveTorusMap_mul`: `H_0(a x) = H_0(a) + H_0(x)` for `a ∈ A_0`. The point `a` is the
  image of a point of `P_0(𝔸)`, so `IsIwasawaCompact.height_map_mul` applies. A private lemma
  states that `toA0` is additive.
- A private lemma (`continuous_linear_height`) shows that `x ↦ λ(H_0(x))` is continuous for every
  linear functional `λ` on `𝔞_0`, as in the module `AdelicCharacteristicShellUnfolding`.

## Bounding the height factor

Two private lemmas bound the factor `‖x‖^r` for every real `r`, whatever its sign.

- `exists_abs_adelicSourceNorm_rpow_le`: if the representation height of `x` is at most
  `H e^E`, then `|‖x‖^r| ≤ A e^{r' E}` with `A, r' ≥ 0` independent of `x` and `E`. For `N = 0`
  the source norm is constant, since the matrix space is a singleton. For `N > 0` the height is
  `κ ‖x‖` with a constant `κ ≥ 1` (`adelicHeight_eq_scalar_mul_sourceNorm`). For `r ≥ 0` the
  bound follows from `‖x‖ ≤ height(x)`. For `r < 0` it follows from `‖x‖ ≥ κ⁻¹`, which
  `one_le_adelicHeight` gives, with `r' = 0`.
- `exists_abs_adelicSourceNorm_siegel_le`: for a finite set `S` of characters that spans
  `X(T) ⊗ ℚ`, the factor at `s = n m a' k`, with `n ∈ ω_N`, `m ∈ ω_M`, `k ∈ K` and `a' ∈ A_0`
  satisfying `|χ(H_0(a'))| ≤ R` for `χ ∈ S`, is at most `A e^{r' R}`. The height is
  submultiplicative (`adelicHeight_mul_le`). The heights of `n`, `m` and `k` are bounded on the
  compact sets `ω_N`, `ω_M` and `K`. The height of `a'` is at most `C₀ e^{r₁ R}` by
  `adelicPositiveTorusLogHeightBound`, using `eval_height_positiveTorusMap` to identify
  `χ(H_0(a'))` with the logarithmic norm of `a'` at `χ`.

## The general statement

`exists_norm_positiveTorusMap_mul_le`: let `f : G(𝔸) → ℂ` satisfy two hypotheses.

1. `f` is left invariant under `P_0(F)`.
2. For every compact factor data `ω` with compact subgroup `K` and every `T_1`, there is `r` such
   that for every `n` there is `B` with
   `|f(x)| ≤ B ‖x‖^r e^{−n ∑_{β ∈ Δ_0^R} β(H_0(x))}` on `S^R(T_1, ω)`.
   Here `Δ_0^R = SR` is any subset of the simple roots.

Fix a compact `Ω ⊆ G(𝔸)`, a real number `τ` and a finite set `S` of characters spanning
`X(T) ⊗ ℚ`. Then there is `r ≥ 0` such that for every `n` there is `B` with

`|f(a c)| ≤ B e^{r R} e^{−n ∑_{β ∈ Δ_0^R} β(H_0(a))}`

for all `a ∈ A_0`, `R ≥ 0` and `c ∈ Ω` such that `|χ(H_0(a))| ≤ R` for `χ ∈ S` and
`β(H_0(a)) ≥ τ` for `β ∈ Δ_0^R`.

The proof follows the structure of the bound in Arthur 1978, §6.

1. `exists_siegelCovering_rationalCovering` gives compact factor data `ω` with compact subgroup
   `K` and `T_0` such that `G(𝔸) = P_1(F) S^{P_1}(T_0, ω)` for every standard `P_1`. The proof
   uses the case `P_1 = P_0`, so no conjugation is involved. Hence `a c = δ s` with `δ ∈ P_0(F)` and
   `s = n m a' k ∈ S^{P_0}(T_0, ω)`.
2. By invariance `f(a c) = f(s)`. By the two height identities and `height_siegel_product`,
   `H_0(a') = H_0(s) = H_0(a) + H_0(c)`.
3. By continuity and compactness, choose `M ≥ 0` bounding `∑_{χ ∈ S ∪ SR} |χ(H_0(c))|` on `Ω`.
   It also bounds each absolute coordinate and `|∑_{β ∈ SR} β(H_0(c))|`. Put
   `T_1 = −(|M − τ| + 1) ⊗ ν`. Every simple root `β` pairs with `ν` to at least `1`, so
   `β(T_1) ≤ −(|M − τ| + 1)`. Then `β(H_0(a')) ≥ τ − M > β(T_1)` for `β ∈ SR`, so `s` lies in
   `S^R(T_1, ω)`, and hypothesis 2 bounds `|f(s)|`.
4. The height factor at `s` is at most `A e^{r' (R + M)}`, because `|χ(H_0(a'))| ≤ R + M` for
   `χ ∈ S`. Since `∑_{β ∈ SR} β(H_0(c)) ≥ −M`, the decay factor at `s` is at most
   `e^{n M} e^{−n ∑_{β ∈ SR} β(H_0(a))}`. The constants `e^{r' M}` and `e^{n M}` go into `B`.

## Moderate growth

`exists_norm_mul_positiveTorusMap_mul_le_of_moderateGrowth`: let `|f(x)| ≤ C ‖x‖^{r_0}` on
`G(𝔸)`. For compact sets `Ω_1`, `Ω_2 ⊆ G(𝔸)` and a finite set `S` of characters spanning
`X(T) ⊗ ℚ` there are `B ≥ 0` and `r ≥ 0` with

`|f(c_1 a c)| ≤ B e^{r R}`

for all `c_1 ∈ Ω_1`, `a ∈ A_0`, `c ∈ Ω_2` and `R ≥ 0` such that `|χ(H_0(a))| ≤ R` for `χ ∈ S`.
No invariance is needed. The representation height is submultiplicative, bounded on `Ω_1` and
`Ω_2` by compactness and continuity, and at most `C₀ e^{r₁ R}` at `a`
(`adelicPositiveTorusLogHeightBound`). Then `exists_abs_adelicSourceNorm_rpow_le` bounds
`‖c_1 a c‖^{r_0}`. For `N = 0` the source norm is constant and `r = 0`.

## Relative truncations

- `exists_norm_relativeTruncation_positiveTorusMap_mul_le`: the general statement applies to
  the relative truncation `Λ^{T,R} φ` (`relativeTruncation`; Arthur 2005, p.73) of a function `φ`
  that is left invariant under the rational points `P_R(F)` of the standard parabolic subgroup
  with `Δ_0^R = SR`. The Siegel-set bounds for `Λ^{T,R} φ` are a hypothesis.
  `Λ^{T,R} φ` is left invariant under `P_R(F)` (`relativeTruncation_rationalParabolic_mul`), and
  `P_0(F) ⊆ P_R(F)` (`parabolicRationalSubgroup_mono`).
- `relativeTruncation_positiveTorusMap_mul_decay_of_rapidDecay`: assume
  `RelativeTruncationRapidDecayStatement` (Arthur 2005, Proposition 13.2(a), for the Levi
  subgroup `M_R`). The theorem has that statement's setting and gives a threshold `c₀` such that
  the bound at the points `a c` holds for every standard `R`, every automorphic form
  `φ ∈ 𝒜_R` and every `T` with `α(T) > c₀` for all simple roots `α`. Invariance of `φ` under
  `P_R(F)` comes from automorphy, since `P_R(F) ⊆ U_R(𝔸) M_R(F)`
  (`StandardParabolicFamily.rationalImage_le_parabolicQuotientSubgroup_of_le`). The Siegel-set
  bounds are the conclusion of the rapid-decay statement.

## References

- J. Arthur, *A trace formula for reductive groups I: terms associated to classes in `G(ℚ)`*,
  Duke Math. J. 45 (1978), §6, p.941 (Siegel sets and the covering of `G(𝔸)`).
- J. Arthur, *An introduction to the trace formula*, Clay Math. Proc. 4 (2005), pp. 70–71 for
  rapid decrease and Proposition 13.2(a), and p. 73 for the relative truncation.
