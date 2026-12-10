# Regular parts as retractions for the Čech complexes of `𝒪(D)ᵃⁿ` on `ℙⁿ_Y`

Let `Y` be an affine scheme locally of finite type over `ℂ` (the hypotheses of
`twistCechRetraction`; the substitution lemmas need neither), `V` an open of `Y(ℂ)`, and
`preimageAn n Y V` its preimage in `ℙⁿ_Y(ℂ)`. For the cover of `ℙⁿ_Y(ℂ)` by the complex points
`chartOpenAn n Y t` of the standard charts `D₊(X t)`, write `U_τ` for the Čech open
`cechOpen (chartOpenAn n Y) (preimageAn n Y V) τ`: the points over `V` with `X t ≠ 0` for all
`t ∈ τ`. This module shows that for an index `k ∉ τ` the regular part operator of the module
`ProjectiveSpaceTwistRegularPart` in the ratio `X k / X i`, `i ∈ τ`, is a retraction in the sense
of `CechRestrictionRetraction` (module `CechRetractionHomotopy`).

The declarations live in `Langlands.Cohomology.ArtinComparison.TwistFrames`.

## Substitution keeps the Čech opens

- `mem_cechOpen_chartOpenAn`, `cechOpen_le_chartOpenAn`: `U_τ` lies in the chart of each
  `t ∈ τ`.
- `ratioSubst_mem_cechOpen`: if `k = i.succAbove j ∉ τ` and `U_τ` lies in the chart of `X i`,
  substituting any value for the ratio `X k / X i` keeps the points of `U_τ` in `U_τ`. The point
  of `Y` does not change, and the other homogeneous coordinates stay nonzero
  (`ratioSubst_mem_chartOpenAn_of_ne`).
- `ratioSubst_mem_cechOpen_cechInsert`: under the same hypotheses (`k = i.succAbove j ∉ τ`,
  `U_τ` inside the chart of `X i`), substituting a nonzero value maps `U_τ` into
  `U_τ ∩ D₊(X k) = U_{τ ∪ {k}}` (`ratioSubst_mem_chartOpenAn_succAbove`).

## The retraction

- `cechChartIndex k τ hk : Fin n` is an index `j` with `(τ 0).succAbove j = k`
  (`succAbove_cechChartIndex`).
- `presheafRes_twistAn`: restriction in the underlying abelian presheaf of `twistAn n D Y` is
  `twistRes` (definitional).
- `twistCechRetraction n D Y V k : CechRestrictionRetraction (twistAn n D Y).val.presheaf
  (chartOpenAn n Y) (preimageAn n Y V) k` has `R_τ = regOpHom (τ 0) (cechChartIndex k τ hk)`,
  the regular part in the ratio `X k / X (τ 0)`, mapping sections over `U_{τ ∪ {k}}` to sections
  over `U_τ`.
  - `retr_res` is `regOp_res_self`: for a section over `U_τ`, the substitution lines through
    points of `U_τ` stay in `U_τ` for all values of the ratio, including `0`
    (`ratioSubst_mem_cechOpen`), so along them the coordinate is entire and equals its own
    regular part.
  - `res_retr` is `res_regOp` followed by `regOp_congr`: on a smaller `U_τ'` the operator is
    computed in the chart of `τ' 0` instead of `τ 0`, and the operators in the direction of `X k`
    do not depend on the chart.
- `coordFun_twistCechRetraction_retr`: for any `i ∈ τ` and `j` with `i.succAbove j = k`, the
  coordinate of `R_τ g` in the frame `X i ^ D` at `x ∈ U_τ` is
  `regPart (ζ ↦ coordFun i g (ratioSubst Y i j x ζ)) (chartRatio Y i x j)`.

## Provenance

Internal to the Library: the retractions feed the homotopies of `CechRetractionHomotopy` in the
proof of local Čech exactness, `ProjectiveSpaceTwistCechTopDegree`.
