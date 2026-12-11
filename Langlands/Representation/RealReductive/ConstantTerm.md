# The `K`-conjugation average and the constant term along a parabolic pair

Module `Langlands.Representation.RealReductive.ConstantTerm`, namespace
`Langlands.RealReductive`. Let `R : RealReductiveGroup 𝔸 G` be a linear real reductive group
(module `Langlands.Representation.RealReductive.Basic`) with maximal compact subgroup
`K = R.maximalCompact`, zero group `⁰G = R.zeroGroup` and Lie algebra `𝔤 = R.lieAlgebra`, and
let `P : ParabolicPair R` be a parabolic pair with Langlands decomposition `P = MAN`: the Levi
subgroup `MA = Z_G(A) = P.leviSubgroup`, its zero group `M = P.zeroLeviSubgroup`, the split
component `𝔞 = P.splitPart` with `A = exp 𝔞`, and the nilradical subgroup
`N = P.nilradicalSubgroup`.

These are the objects in which Wallach reduces Harish-Chandra's invariant integral on a
θ-stable Cartan subgroup `H = TA` to the invariant integral of a compact Cartan subgroup of a
Levi factor (Wallach 1988, 7.4.8–7.4.10, printed pp. 248–250; Knapp 1986, Lemma 10.17, printed
p. 351): one first averages over conjugation by `K`, then takes the constant term along `P`.
They are the objects of the reduction route of S14.3 in the design note
`notes/representation/real-reductive-groups-design.md` (work package WP14).

## Definitions

- `RealReductiveGroup.conjugationAverage R f x`, for `f : ⁰G → ℂ` and `x ∈ ⁰G`, is the
  Bochner integral
  `∫_K f(k x k⁻¹) dk`
  for the normalized Haar measure `dk = R.maximalCompactHaar` of `K` (module
  `Langlands.Representation.RealReductive.Induction`), where `k` is mapped into `⁰G` by the
  inclusion `R.maximalCompact_le_zeroGroup`. This is the function `f̄` of Wallach 1988,
  7.4.4 (1), printed p. 245. As every Bochner integral, it is `0` at points where the
  integrand is not integrable; for continuous `f` the integrand is continuous on the compact
  group `K`, so it is integrable.

- `ParabolicPair.constantTerm P μN f m`, for a measure `μN` on `N` (in the intended use a Haar
  measure), `f : ⁰G → ℂ` and `m` in the Levi slice `P.leviSlice = MA ∩ ⁰G` (module
  `Langlands.Representation.RealReductive.ParabolicInducingSlice`), is
  `e^{−ρ(H(m))} ∫_N f(n m) dn`.
  Here `H(m) = P.splitCoord m ∈ 𝔞` is the split coordinate of `m` in `MA = M × A` (module
  `Langlands.Representation.RealReductive.ParabolicLanglands`), `ρ = P.rho` is the half-sum
  of the positive roots of `(P, A)` with multiplicities (module
  `Langlands.Representation.RealReductive.Parabolic`), and `n` is mapped into `⁰G` by
  `ParabolicPair.nilradicalSubgroup_le_zeroGroup`. Writing `m = m₀ a` with `m₀ ∈ M` and
  `a = exp H(m) ∈ A`, the factor `e^{−ρ(H(m))}` is `a^{−ρ}`, and the definition is
  Harish-Chandra's constant term `f^P(m₀ a) = a^{−ρ} ∫_N f(n m₀ a) dn` in the form of
  Wallach 1988, 7.2.1, printed p. 231. The integral is again a Bochner integral, `0` where
  the integrand is not integrable. Since `Ad(a)` scales the Haar measure of `N` by
  `a^{2ρ}`, the same function is `a^{ρ} ∫_N f(m₀ a n) dn`, the normalization
  `δ_P(m)^{1/2} ∫_N f(mn) dn` used elsewhere in the literature; the module states only the
  first form.

- `ParabolicPair.splitZeroPart P : Submodule ℝ 𝔞` is the subspace `𝔞 ∩ ⁰𝔤` of the vectors
  `Y ∈ 𝔞` with `exp(tY) ∈ ⁰G` for every real `t`: the preimage of `R.lieZeroGroup` (module
  `Langlands.Representation.RealReductive.CartanSubgroupPolar`) under the inclusion
  `𝔞 → 𝔤`. The lemma `ParabolicPair.mem_splitZeroPart` unfolds membership.

- `ParabolicPair.splitZeroExp P Y`, for `Y ∈ 𝔞 ∩ ⁰𝔤`, is `exp Y = P.splitPartExp Y` as an
  element of the Levi slice `MA ∩ ⁰G`; `ParabolicPair.coe_splitZeroExp` states that its
  underlying element of `G` is `R.exp Y`.

- `ParabolicPair.leviZeroToSlice P : P.leviGroup.zeroGroup →* P.leviSlice` is the inclusion
  of the zero group `⁰(MA)` of the Levi group `P.leviGroup` (module
  `Langlands.Representation.RealReductive.LeviGroup`) into `MA ∩ ⁰G`. An element of
  `⁰(MA)` lies in `M = P.zeroLeviSubgroup` by the definition of `M`, and `M ≤ ⁰G` is
  `ParabolicPair.zeroLeviSubgroup_le_zeroGroup` (module
  `Langlands.Representation.RealReductive.ParabolicZeroLeviSlice`).
  `ParabolicPair.coe_leviZeroToSlice` states that the map is the identity on underlying
  elements of `G`, and `ParabolicPair.continuous_leviZeroToSlice` that it is continuous.

The Levi slice is the product of the images of the last two maps: `MA ∩ ⁰G = M · exp(𝔞 ∩ ⁰𝔤)`,
since `MA = M × A` and `A = exp 𝔞`. Restricting the constant term of `f̄` to
`M × {exp Y}` gives the functions `u_Y(m) = f̄^P(m exp Y)` on `⁰(MA) = M` to which the
invariant integral of the Levi group is applied in the reduction of Wallach 1988, 7.4.10
(the functions `u_a` of the design note). This module states none of the properties of these
functions.

## Sources

- N. R. Wallach, *Real Reductive Groups I*, Academic Press, 1988: 7.2.1, printed p. 231 (the
  constant term); 7.4.4 (1), printed p. 245 (the average over `K`-conjugation); 7.4.8–7.4.10,
  printed pp. 248–250 (the reduction in which both appear).
- A. W. Knapp, *Representation Theory of Semisimple Groups: An Overview Based on Examples*,
  Princeton University Press, 1986: Lemma 10.17, printed p. 351 (the parallel reduction to
  `MA`).
