# Constant terms of continued finite Eisenstein families

Module `Langlands.Global.AdelicEisensteinFamilyConstantTermMeromorphy`, namespace
`Langlands.Global.EisensteinFamilyConstantTerm`.

## Statements

### Enlarging a domain of holomorphy

`isMeromorphicOn_of_eqOn_inter`: let `O ⊆ ℂᵐ` be open and dense and `f` holomorphic on `O`.
If `f'` is meromorphic with domain of holomorphy `D` (in the Library's sense
`IsMeromorphicOn`, see `isMeromorphicOn_iff`) and `f = f'` on `O ∩ D`, then `f` is meromorphic
with domain of holomorphy `O`.

`isMeromorphicInCoordinatesOn_of_eqOn_inter` is the same statement in linear coordinates: `O`
is open and dense in coordinates, `f ∘ e` is holomorphic on `e⁻¹ O` for every linear
isomorphism `e : ℂⁿ ≃ X`, `f'` is meromorphic in coordinates with domain `D`, and `f = f'` on
`O ∩ D`. Then `f` is meromorphic in coordinates with domain `O`.

### Constant terms of a continued family

`eisensteinFamily_constantTerm`. Fix a parabolic root presentation `r` of `p : P → G` with Levi
`l : M → P`, unipotent radical `iU : U → P` and split component `A`, a maximal compact
subgroup `K` with the Iwasawa property for `P`, and the analytic data `rho`, `hsmooth`, `hcalc`
of the Library's automorphic forms. Let:

- `v_j` (`j < q`) be automorphic functions on `U(𝔸) M(F) \ G(𝔸)`;
- `b_j` be entire functions of the parameter `λ ∈ X^*(P) ⊗ ℂ`;
- `E` be a function of `λ` such that `λ ↦ E(λ)(g)` is meromorphic in coordinates with one domain
  of holomorphy `D_E` for every `g`.

Suppose that in every chart `e : ℂᵐ ≃ X^*(P) ⊗ ℂ` and for every `R` there is a nonempty open
set of `t` such that every `e t` is `R`-regular and `E(e t) = ∑_j b_j(e t) E(v_j, e t)`. Then:

1. `E(λ)` is continuous for every `λ ∈ D_E`;
2. `E(λ)` is left invariant under `G(F)` for every `λ ∈ D_E`;
3. let `j' : H → G` be a closed immersion of a smooth, connected, unipotent group. For every
   `g₀`, the constant term `λ ↦ ∫_{H(F) \ H(𝔸)} E(λ)(h g₀) dh` (`subgroupConstantTerm`) is
   meromorphic in coordinates with domain of holomorphy `D_E`.

The domain in (3) is the domain `D_E` of the family itself. The Library's single-series result
`UnitaryExponent.isMeromorphicInCoordinatesOn_subgroupConstantTerm` gives the constant term of a
continuation of one Eisenstein series with the domain of that continuation. Here the family is
an arbitrary meromorphic function that equals the finite sum near regular parameters, and its
domain `D_E` may differ from the domains of the individual continuations.

This is the Eisenstein-series part of the meromorphic continuation used in Lapid 2011, p.322.
The Eisenstein series continue meromorphically with values in functions of uniform moderate
growth (Bernstein–Lapid 2024, Theorem 2.3). The constant term at a point is an integral over
the compact quotient `H(F) \ H(𝔸)`, so it is holomorphic wherever the continued family is
holomorphic and jointly continuous.

## The proof

*Enlarging the domain.* The domain `O` is open and dense, and `f` is holomorphic on it. Fix a
point `s₀`. The meromorphy of `f'` gives a connected open neighbourhood `W` of `s₀` and functions
`g`, `h` holomorphic on `W`, with `g` not identically zero, such that `g f' = h` on `D ∩ W`.
Then `g f = h` on `(O ∩ W) ∩ D`. Since `D` is open and dense, `O ∩ W` lies in the closure of
`(O ∩ W) ∩ D`. Both sides are continuous on `O ∩ W` (`EqOn.of_subset_closure`), so `g f = h`
on `O ∩ W`. These are the local data for `f` with domain `O`. The coordinate version applies
this in every chart.

*Continuity and invariance.* `eisensteinFamilyRegularity`, applied to `eisensteinPointwiseContinuation`
and `eisensteinJointRootHyperplane` (Bernstein–Lapid 2024, Theorem 2.3 (1), (6)), gives in
every chart `e` that `(s, g) ↦ E(e s)(g)` is continuous on `e⁻¹ D_E × G(𝔸)`, and that `E(λ)`
is left `G(F)`-invariant for `λ ∈ D_E`. Statement (1) follows by restricting the joint continuity
in the chart `e₀` given by a basis to the slice `s = e₀⁻¹ λ`.

*Constant terms.* Fix `j'`, `g₀`. The quotient `H(F) \ H(𝔸)` is compact
(`AdelicSubgroupPoints.compactSpace_rationalQuotient_range_unipotent`).

1. `eisensteinPointwiseContinuation` gives continuations `E_j` of the individual series
   `E(v_j, ·)` with one domain of holomorphy `D_P`. These equal the series at `R₁`-regular
   parameters.
2. Each `E_j` is a family as in the statement, with the single vector `v_j` and weight `1`. So
   `eisensteinFamilyRegularity` makes `E_j(λ)` continuous and `G(F)`-invariant for `λ ∈ D_P`.
   The patches come from the hypothesis on `E` at radius `max R R₁`.
3. `UnitaryExponent.isMeromorphicInCoordinatesOn_subgroupConstantTerm` makes
   `λ ↦ ∫ E_j(λ)(h g₀) dh` meromorphic in coordinates with domain `D_P`. With
   `D₀ = ⋂_j D_P`, the sum `∑_j b_j(λ) ∫ E_j(λ)(h g₀) dh` is meromorphic in coordinates with
   domain `D₀`. Here `UnitaryExponent.isMeromorphicInCoordinatesOn_mul_entire` handles the entire
   weights and `UnitaryExponent.isMeromorphicInCoordinatesOn_finsetSum` the sum.
4. On a nonempty open patch of `R₁`-regular parameters, `E` and `∑_j b_j E_j` both equal the
   sum of the series. `eqOn_meromorphic_sum_of_eqOn_open`, a form of the identity theorem,
   gives `E(λ) = ∑_j b_j(λ) E_j(λ)` for all `λ ∈ D_E ∩ D₀`. Each integrand
   `h ↦ E_j(λ)(h g₀)` is integrable on the compact quotient
   (`integrable_subgroupConstantTermIntegrand`, from step 2 and
   `rationalImage_le_rationalSubgroup`). The integral is linear, so the constant term of `E(λ)`
   equals the meromorphic sum of step 3 on `D_E ∩ D₀`.
5. In every chart, the constant term of `E` is holomorphic on the preimage of `D_E`
   (`UnitaryExponent.differentiableOn_subgroupConstantTerm`). This needs the joint continuity
   and invariance from *Continuity and invariance*, and the holomorphy of each
   `λ ↦ E(λ)(g)` on `D_E`. `D_E` is open and dense in coordinates (`(hE 1).isOpenDenseInCoordinates`).
   So `isMeromorphicInCoordinatesOn_of_eqOn_inter`, applied with `O = D_E` and the function of
   step 3, gives (3).

## Sources

- E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*, in: On
  Certain L-Functions, Clay Math. Proc. 13 (2011), pp. 309–331, registered as
  `lapid-2011-asymptotic-inner-product-truncated-eisenstein`: p.322 (analytic continuation of
  (13)).
- J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein series*, J. Amer.
  Math. Soc. 37 (2024), 187–234, registered as
  `bernstein-lapid-2024-meromorphic-continuation-eisenstein`: Theorem 2.3 (1), (6).
