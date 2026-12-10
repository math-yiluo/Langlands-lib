# Local Čech exactness of `𝒪(D)ᵃⁿ` on `ℙⁿ_Y` for the standard charts

Let `Y` be an affine scheme locally of finite type over `ℂ`, `π : ℙⁿ_Y(ℂ) → Y(ℂ)` the projection
on complex points and `D : ℕ`. This module proves

`TwistFrames.isLocallyCechExact_twistAn (n D q : ℕ) : IsLocallyCechExact (twistAn n D Y).val.presheaf
(complexPointMap (complexProjectiveSpaceProjection n Y)) (chartOpenAn n Y) q`:

for every open `V ⊆ Y(ℂ)`, every Čech cocycle of degree `q + 1` of `𝒪(D)ᵃⁿ` for the cover of
`π⁻¹(V)` by the complex points of the standard charts `D₊(X 0), …, D₊(X n)` is a coboundary over
`π⁻¹(V)` itself. (`IsLocallyCechExact`, module `LocalCechExactness`, only asks for this over the
preimage of some smaller neighbourhood of each point of `V`; the proof takes `V` itself.)

No reducedness of `Y` is assumed. This concerns `twistAn n D Y`, the module analytification
`complexModuleAnalytification` over the Library's sheaf `complexHolomorphicRings` of scalar
holomorphic functions on the complex points (module `ComplexModuleAnalytification`). Its germs
are scalar germs and do not see nilpotents, so this sheaf models the reduced analytic space
`(Yᵃⁿ)_red` and its projective space, not the analytic space of SGA 1, Exposé XII, §1.1, whose
structure sheaf retains the nilpotents of `𝒪_Y`.

## Removing all indices

The homotopies of `CechRetractionHomotopy` for the retractions `twistCechRetraction n D Y V k`
of `ProjectiveSpaceTwistCechRetraction` (regular parts in the ratio `X k / X i`) are applied
for `k = 0, 1, …, n` in turn (`cechRetractionIter`). The result is cohomologous to the given
cocycle and vanishes on every tuple missing an index.

- If `q + 2 < n + 1`, every tuple of length `q + 2` misses an index, and
  `exists_cechDiff_eq_of_lt` finishes the proof.
- If `q + 2 > n + 1`, there are no tuples of length `q + 2` (`isEmpty_orderEmbedding_fin`).
- If `q + 1 = n`, the only tuple is `σ = (0, 1, …, n)`, and the top-degree theorem below shows
  that the iterate is zero (`exists_cechDiff_eq_sub_cechRetractionIter`).

## The top degree

`cechRetractionIter_twistCechRetraction_top`: for `n = q + 1`, applying the steps for all indices
`0, …, n` to any cochain `c` of degree `q + 1` (no cocycle condition is needed) gives zero. Let
`c_m` be the cochain after the steps for `0, …, m - 1`.

1. *Coordinates.* Fix a point `y ∈ V`. On the open torus where all ratios `u_l = X l / X n`,
   `l < n`, are nonzero, the fibre point over `y` with ratios `u` lies in `U_σ`. Let
   `F m u = coordFun n (c_m σ) (fibrePoint Y n y u)`, the coordinate in the frame `X n ^ D`.
   By `coordFun_twistCechRetraction_retr` and `cechRetractionStep_apply_of_eq`, for `m < n` and
   `u` with all coordinates nonzero,
   `F (m + 1) u = F m u - regPart (ζ ↦ F m (update u m ζ)) (u_m)`. `F 0` is continuous at every
   point of the torus `|u_l| = 1` (`continuousAt_coordFun_fibrePoint`, from the normal form of
   `ComplexAffineOpenNormalForm`), and, for `m < n` and `u` with all coordinates nonzero, the
   functions `ζ ↦ F m (update u m ζ)` are holomorphic on `ℂ \ {0}`
   (`differentiableOn_coordFun_ratioSubst`).
2. *A bound.* `RegularPart.exists_bound_iterate_sub_regPart` (stated for arbitrary functions
   `F : ℕ → (Fin N → ℂ) → ℂ` with the three properties of step 1: continuity of `F 0` at every
   point of the torus, and, for `m < N` and `u` with all coordinates nonzero, holomorphy of the
   slices `ζ ↦ F m (update u m ζ)` on `ℂ \ {0}` and the recursion): `F N` is bounded on the
   region where all `|u_l| ≥ 2`. By induction on `m`, `F m` is bounded where `|u_l| ≥ 2` for `l < m` and
   `|u_l| = 1` for `l ≥ m`: for `m = 0` by compactness of the torus, and the induction step is
   `norm_sub_regPart_le` with `r = 1`, which bounds the principal part at `|u_m| ≥ 2` by the
   bound on the circle `|ζ| = 1`.
3. *The last step.* It remains the step for the index `n`, computed in the chart of `X 0` with the
   ratio `ζ = X n / X 0` (index `j = Fin.last q`). At a point `x = chartPoint Y 0 y v` of `U_σ`,
   substituting `ζ` gives a point whose frame-`X 0 ^ D` coordinate is
   `ζ^D · F n (v_l / (ζ v_0))_l` (`coordFun_chartPoint_transition'`, `ratioSubst_chartPoint`).
   For `0 < |ζ| < min(1, min_l |v_l| / (2 |v_0|))` the ratios `v_l / (ζ v_0)` have modulus at
   least `2`, so this coordinate is bounded by `C · |ζ|^D ≤ C`; here `D ≥ 0` is used. By
   `regPart_eq_self_of_bounded` (removable singularities) the coordinate of `c_n σ` along the
   substitution equals its regular part, so the last step
   `c_n σ - (regular part of c_n σ)` vanishes at `x` (`ratioSubst_self`). By
   `ext_of_coordFun` the section `c_{n+1} σ` is zero.

## Auxiliary lemmas

`fibrePoint_mem_chartOpenAn` (a fibre point lies in the chart of `X l` when its `l`-th homogeneous
coordinate is nonzero), `ratioSubst_fibrePoint`, `chartRatio_ne_zero` (the ratio `X k / X i` does
not vanish on the intersection of the charts of `X i` and `X k`; outside the chart of `X i` the
function `chartRatio` is `0` by the convention of `complexLocalValue`),
`ratioSubst_mem_cechOpen_of_ne_zero` (substituting a nonzero value for a ratio `X k / X i`,
`i ∈ τ`, keeps the points of `U_τ` in `U_τ`).

## Provenance

The model is the Laurent-series computation of Čech cohomology of the structure sheaf: SGA 1,
Exposé XII, proof of Théorème 4.2, case 1), computes the Čech cohomology of `𝒪` on
`B × ℙⁿ(ℂ)` for a ball `B` and the cover by the standard Stein opens by Laurent expansion of the
cochains in the homogeneous coordinates, and Serre, *Géométrie algébrique et géométrie
analytique*, n° 13, footnote (4) to Lemme 4, indicates the same direct computation for `𝒪` on
the absolute `ℙⁿ(ℂ)`. Neither treats twists. The argument of this module is derived from that
computation and extends it: the Laurent expansions are replaced by regular parts in one ratio at
a time (module `PuncturedPlaneRegularPart`) used as signed retractions
(`CechRetractionHomotopy`), the top degree is handled by the growth bound of step 2 and the
removable singularity theorem of step 3, which is where `D ≥ 0` enters, and the result holds for
every nonnegative twist over `π⁻¹(V)` for an arbitrary open `V`, since the regular parts are taken
along the fibres of `π`. For the algebraic counterpart for `𝒪(d)` on `ℙⁿ_R`, the module
`StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Cohomology.OrderedCechMonomialModel` identifies
the ordered Čech cochains with the Laurent model as additive groups (`twistOrdCochainEquiv`),
and the module `StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Cohomology.TwistCohomologyMonomial`
proves, by `twistCohomologyIsoNegativeSucc`, that for `n > 0` and every integer `d` the top
cohomology `Hⁿ(ℙⁿ_R, 𝒪(d))` is isomorphic to the module `negativeTwistPart` spanned by the
homogeneous Laurent monomials of total degree `d` whose exponents are all strictly negative. The condition `n > 0` matters: for
`n = 0`, `twistCohomologyIsoChartUnivZeroDim` identifies `H⁰(ℙ⁰_R, 𝒪(d))` with the degree-`d`
part of `R[T₀, 1/T₀]`, spanned by `T₀ᵈ`; for `d ≥ 0` and `R ≠ 0` it is nonzero although no
monomial of degree `d` has a negative exponent.
