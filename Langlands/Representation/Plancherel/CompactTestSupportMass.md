# Masses of test supports: `(P₊ ∩ K) Q` and the test orbit

This module computes two masses that occur when test vectors supported near
the identity are paired and integrated:

1. the Haar mass of the set `(P₊ ∩ K) Q` of a compact open subgroup `K`, for an
   open subgroup `Q ≤ K`, through an opposite-cell integral formula for a larger
   parabolic subgroup `P ⊇ P₊`;
2. the quotient mass of the image of `Q ∩ U'` in `(U ∩ U') \ U'` (the set
   `sourceTestOrbit U U' Q` of the module `StandardIntertwiningNonvanishing`),
   which equals the Haar mass of `Q ∩ N` for a normal subgroup `N` of `U'`
   with `U ∩ N = 1`, provided both traces factor:
   `K ∩ U' = (K ∩ U ∩ U')(K ∩ N)` and `Q ∩ U' = (Q ∩ U ∩ U')(Q ∩ N)`, with the
   Haar measures normalized on the traces of `K` (see
   `measureReal_sourceTestOrbit_eq` below). The factorization of the `Q` trace
   does not follow from that of `K`, even for a normal complement: in
   `G = U' = K = C₂ × C₂` with `U` and `N` the two factors and `Q` the
   diagonal, the image of `Q` is the whole quotient, of mass `1`, while
   `Q ∩ N = 1` has mass `1/2`.

## Source

Both are derived computations. They serve the proof of formula (4) of
Waldspurger, *La formule de Plancherel pour les groupes p-adiques d'après
Harish-Chandra* (2003), Proposition V.1.1 (printed p. 292, one-based PDF
p. 58). There, for `v̌` supported on `P'(Ū' ∩ K)`, the integral over `P' \ G`
is `γ(G|M')⁻¹` times the integral over `Ū'`, and `Ū'` may be replaced by
`Ū' ∩ K`. In this module the opposite-cell formula enters only as the
hypothesis `hcell` of `measureReal_compactCellSet_eq`, a compact form of that
step. Its shape is the conclusion of `CompactOppositeCellIntegralStatement`
(module `RationalSourceCompactCellPairing`), with `c = γ⁻¹` there. The
index computation in the second part follows the equality
`mes(U ∩ H) = [U ∩ K : U ∩ H]⁻¹` for Haar measures normalized on `U ∩ K`
(`HarishChandraSchwartz.measure_eq_inv_relIndex`, module `ParabolicHaar`).

## Definitions

- `compactCellSet K P₊ Q`, for subgroups `K, P₊, Q` of a group `G`, is the set
  `K ∩ (P₊ Q) = { x ∈ K : x = p q, p ∈ P₊, q ∈ Q }`.

  When `Q ≤ K` this set is `(P₊ ∩ K) Q`: if `x = p q ∈ K` with `q ∈ Q ≤ K`, then
  `p = x q⁻¹ ∈ K`, and conversely `(P₊ ∩ K) Q ⊆ K`. For arbitrary `Q` the two
  sets differ (for `K = P₊ = 1` and `Q = G` the first is `{1}`, the second `G`).

## Results on `compactCellSet`

`G` is a group; `K, P, O, P₊, Q, U` are subgroups. Write
`C = compactCellSet K P₊ Q = K ∩ (P₊ Q)`; the first two results hold for
arbitrary `Q`.

- `mul_mem_compactCellSet_iff`: for `y ∈ P₊ ∩ K`, `y x ∈ C ↔ x ∈ C`.
- `mul_mem_compactCellSet_iff_of_opposite`: assume `P₊ ≤ P`, `P ∩ O = 1`
  (`hdisj`) and that every `q ∈ Q` is a product `q₁ q₂` with `q₁ ∈ P ∩ Q`,
  `q₂ ∈ O ∩ Q` (`hQdec`). For `k ∈ K ∩ P` and `v ∈ O ∩ K`,
  `k v ∈ C ↔ v ∈ Q ∧ k ∈ C`.
- `measureReal_compactCellSet_eq` (**mass of `(P₊ ∩ K) Q`**). In addition, `G`
  and a group `H` carry measurable structures with measurable multiplication.
  Let `μ` be a left invariant measure on `G` with `μ(K) < ∞` and `K`
  measurable. Let `ν` be a measure on `O`, and `c ∈ ℂ` a constant such that
  for every strongly measurable `f : G → ℂ` that is left invariant under
  `P ∩ K` and vanishes off `P (O ∩ K)`,

  `∫_K f dμ = c · ∫_{O ∩ K} f dν`  (`hcell`).

  Let `ι : H → G` be a measurable homomorphism into `K ∩ P`, and `μ'` a right
  invariant probability measure on `H`. Assume `P₊ ≤ P`, `Q ≤ K`, `P ∩ O = 1`,
  `Q = (P ∩ Q)(O ∩ Q)` as above, and let `U ≤ P₊` be a subgroup normalized by
  `ι(H)` (`hUPp`, `hUnorm`) such that every `p ∈ P ∩ K` has `ι(h)⁻¹ p ∈ U` for
  some `h ∈ H` (`hPK`). Since `ι(H) ⊆ K ∩ P` and `U ≤ P`, `hPK` says exactly
  `K ∩ P = ι(H) (U ∩ K)`; it does not require `U ≤ K`. If `C` and `Q` are
  measurable, then (with `C = (P₊ ∩ K) Q`, as `Q ≤ K`)

  `μ(C) = c · ν(O ∩ Q) · μ'{h : ι(h) ∈ C}`

  (real masses, as complex numbers).

In the intended application `P = P'` has Levi factor `M'` and unipotent
radical `U = U'`, `O = Ū'`, `ι` is the inclusion of `K' = K ∩ M'` with
`K ∩ P' = (K ∩ M')(K ∩ U')` (so `hPK` holds with the full radical `U'`, which
is not contained in `K`), and the last factor is the Haar mass of the points of
`K'` that lie in `(P₊ ∩ K) Q`.

## Results on the test orbit

`G` is a topological group.

- `measureReal_compactOpenQuotientOrbit`: for a closed subgroup `H` of a
  topological group `X` with Borel σ-algebra, a compact open subgroup `J` of
  `X`, a measure `μ` on `X`, a right invariant measure `μ_H` on `H` that is
  finite on compact sets and positive on nonempty open sets, and a measure `ν`
  on `H \ X` compatible with them (`QuotientIntegration.IsCompatible H μ μ_H ν`),
  the image of `J` in `H \ X` has real mass `μ(J) / μ_H(H ∩ J)`.
- `relIndex_comap_eq_relIndex_inf_range`: for a homomorphism `ι : H → G` and
  subgroups `Q ≤ K` of `G`, `[ι⁻¹K : ι⁻¹Q] = [K ∩ ι(H) : Q ∩ ι(H)]`.
- `measure_comap_eq_inv_relIndex`: let `ι : H → G` be a homomorphism of
  topological groups that is a closed embedding, `Q ≤ K` open subgroups of `G`
  with `K` compact, and `μ` a left invariant measure on `H` (Borel σ-algebra)
  with `μ(ι⁻¹K) = 1`. Then `μ(ι⁻¹Q) = [K ∩ ι(H) : Q ∩ ι(H)]⁻¹`.
- `measureReal_sourceTestOrbit_eq` (**quotient mass of the test orbit**). Let
  `G` be a locally compact nonarchimedean group, `U, U', N` closed subgroups
  with `N ≤ U'`, `N` normalized by `U'` and `U ∩ N = 1`, and `Q ≤ K` compact
  open subgroups such that

  `K ∩ U' = (K ∩ U ∩ U')(K ∩ N)` and `Q ∩ U' = (Q ∩ U ∩ U')(Q ∩ N)`.

  Let `μ'` be a left invariant measure on `U'`, `μ_I` a left Haar measure on
  `U ∩ U'` (`U.subgroupOf U'`) that is also right invariant, and `μ_N` a left
  invariant measure on `N`, each of mass one on its intersection with `K`
  (Borel σ-algebras), and `ν` a measure on `(U ∩ U') \ U'` compatible with
  `μ'` and `μ_I`. Then

  `ν(sourceTestOrbit U U' Q) = μ_N(Q ∩ N)`

  (real masses).

In the intended application the variables `U` and `U'` of this theorem are the
radicals of the source and target parabolic subgroups of a standard
intertwining integral `J_{P₂|P₁}` (the integral runs over
`(U ∩ U') \ U'`), and `ν(sourceTestOrbit U U' Q)` is the scalar of
`HasIntegral.eval_one_sourceTestVector`. To avoid a clash with this notation,
write `P_o = M_o U_o` for the outer parabolic subgroup (the `P' = M'U'` of
Waldspurger's proof of (4)) and `Ū_o` for the opposite radical. For the
operator `J_{P̄_o|P_o}` of printed p. 292 the source radical is `U = U_o` and
the target radical `U'` and `N` are both `Ū_o`. For an operator `J_{P₂|P₁}`
with `P₁ ⊆ P_o` whose target has radical `(U_{P₁} ∩ M_o) Ū_o`, the theorem is
applied with `U = U_{P₁}`, `U'` that target radical and `N = Ū_o`, its normal
factor; the `K` and `Q` trace factorizations above are then hypotheses to be
verified for the chosen `K` and `Q`.

## Proofs

**Group lemmas.** For `mul_mem_compactCellSet_iff`, `y⁻¹ p` and `y p` stay in
`P₊`. For `mul_mem_compactCellSet_iff_of_opposite`, write `k v = p q₁ q₂`; then
`(p q₁)⁻¹ k = q₂ v⁻¹` lies in `P ∩ O = 1`, so `k = p q₁` and `v = q₂ ∈ Q`.

**Mass of `(P₊ ∩ K) Q`.** Let `S = (P₊ ∩ K) Q` and
`f(g) = ∫_H 1_S(ι(h) g) dμ'(h)`, which is strongly measurable by Fubini
measurability (`integral_prod_left'`).

- *Invariance.* For `p ∈ P ∩ K` write `p = ι(h₀) u` with `u ∈ U ∩ K`. Right
  invariance of `μ'` absorbs `ι(h₀)`. Then `ι(h) u ι(h)⁻¹ ∈ U ≤ P₊` lies in
  `P₊ ∩ K`, and `mul_mem_compactCellSet_iff` removes it, so `f(p g) = f(g)`.
- *Support.* If `ι(h) g = p q₁ q₂ ∈ S`, then
  `g = (ι(h)⁻¹ p q₁) q₂ ∈ P (O ∩ K)`.

Hence `hcell` applies to `f`. On the left, Fubini (`integral_integral_swap`,
the integrand is bounded by `1` on the finite measure `μ|_K × μ'`) and left
invariance of `μ` give `∫_K f dμ = μ(S)`, since `ι(h)⁻¹ S ⊆ K`. On the right,
for `v ∈ O ∩ K`, `mul_mem_compactCellSet_iff_of_opposite` gives
`f(v) = 1_Q(v) · μ'(ι⁻¹S)`, so `∫_{O ∩ K} f dν = ν(O ∩ Q) · μ'(ι⁻¹S)`.

**Image of a compact open subgroup.** The quotient average of `1_J` over
`H` is `μ_H(H ∩ J)` times the indicator of the image of `J`
(`quotientAverage_compactOpen_leftCoset_indicator` at `x = 1`). The integral
formula of the compatible measure `ν` then gives
`μ_H(H ∩ J) · ν(image) = μ(J)`, and `μ_H(H ∩ J) > 0` because `H ∩ J` is open,
nonempty and compact.

**Traces.** `ι⁻¹Q ≤ ι⁻¹K` have relative index
`[ι(ι⁻¹K) : ι(ι⁻¹Q)]` (`Subgroup.relIndex_comap`), and
`ι(ι⁻¹K) = ι(H) ∩ K`. The index is finite because `ι⁻¹K` is compact and
`ι⁻¹Q` open (`Haar.finiteIndex_subgroupOf_compact_open`), and
`HarishChandraSchwartz.measure_eq_inv_relIndex` gives the mass.

**Test orbit.** By the image formula with `X = U'`, `H = U ∩ U'` and
`J = Q ∩ U'`, `ν(sourceTestOrbit U U' Q) = μ'(Q ∩ U') / μ_I(Q ∩ U ∩ U')`.
The trace formula, applied to the inclusions of `U'`, `U ∩ U'` and `N` (closed
embeddings, with ranges `U'`, `U ∩ U'` and `N`), gives
`μ'(Q ∩ U') = a⁻¹`, `μ_I(Q ∩ U ∩ U') = b⁻¹` and `μ_N(Q ∩ N) = d⁻¹` for the
indices `a = [K ∩ U' : Q ∩ U']`, `b = [K ∩ U ∩ U' : Q ∩ U ∩ U']` and
`d = [K ∩ N : Q ∩ N]`. The two factorizations give `a = b d`
(`SourceGammaIndexProduct.relIndex_inf_eq_mul` with `X = U'`,
`B = U ∩ U'`). Here `b ≠ 0` because `μ_I(Q ∩ U ∩ U')` is finite. So
`a⁻¹ / b⁻¹ = d⁻¹`.
