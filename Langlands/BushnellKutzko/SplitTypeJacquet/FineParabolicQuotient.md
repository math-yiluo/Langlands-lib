# Fine parabolic quotients of relative unit groups

Module `Langlands.BushnellKutzko.SplitTypeJacquet.FineParabolicQuotient`.

## Setting

Notation as in `MaximalJQuotient`: `M` is a stratum whose centralizer chain over `𝒪[E]` has
period one. In addition `A` is a lattice chain over `𝒪[F]` normalized by `Eˣ` whose centralizer
chain is `L` (`hL`), with `U(𝔄) ≤ U(𝔄_M)` (`hAM`) and `L.lattice 0` the zeroth lattice of the
centralizer chain of `M`. The coordinates `c`, `ϖ`, `ν` are those of `L`, and `D` is a block
shape of size `m + 1` whose blocks list the layers of `L` in reversed order (`hD`). Write
`U(𝔅) = relativeUnitFiltration A M.b 0` for the fine relative units, `U(𝔅_M)` for the maximal
ones, `Q` for the standard parabolic `D.parabolic` of `GL_{m+1}(𝓀[E])`, and `J`, `J¹` for the
groups of the simple stratum `M`.

## Relative units

- `fineRelativeUnits_le_maximal`: `U(𝔅) ≤ U(𝔅_M)`.
- `maximalRelativeReduction_mem_parabolic_iff`: for `x ∈ U(𝔅_M)`, the reduction of `x` lies in
  `Q` if and only if `x ∈ U(𝔅)`.
- `fineUnitReduction : U(𝔅) →* Q`, the restriction of `maximalRelativeReduction`;
  `fineUnitReduction_surjective`.
- `fineLeviReduction : U(𝔅) U¹(𝔄) →* D.Levi` is the Levi projection of `fineUnitReduction` on
  `U(𝔅)`, extended by the identity on `U¹(𝔄)`. The extension exists because
  `U(𝔅) ∩ U¹(𝔄) = U¹(𝔅)` reduces into the unipotent radical of `Q`. Its values on the two
  factors are `fineLeviReduction_apply_fineUnits` and `fineLeviReduction_apply_congruence`.

## The parabolic pullback in J

Assume that `M` is simple with `M.r = 0`, and write `P = U(𝔅) J¹`.

- `fineParabolic_le_maximalJ`: `P ≤ J`.
- `maximalJReduction_mem_parabolic_iff`: for `g ∈ J`, `maximalJReduction g ∈ Q` if and only if
  `g ∈ P`. Reduction kills `J¹` and is onto `Q` already on `U(𝔅)`.
- `fineParabolicReduction : P →* Q`, with values `fineParabolicReduction_apply_fineUnits` and
  `fineParabolicReduction_apply_simpleJOne` on the two factors, and
  `fineParabolicReduction_surjective`.
- `fineParabolic_le_fineProduct`: if `U¹(𝔄_M) ≤ U¹(𝔄)` then `P ≤ U(𝔅) U¹(𝔄)`.
- `fineLeviReduction_comp_fineParabolic`: under the same hypothesis, the restriction of
  `fineLeviReduction` to `P` is the Levi projection of `fineParabolicReduction`. Both sides are
  evaluated on the factors `U(𝔅)` and `J¹` of `P`.

## Source

C. J. Bushnell and P. C. Kutzko, *The admissible dual of GL(N) via compact open subgroups*
(1993). Hereditary orders and their unit groups are described through lattice chains in §1.1,
printed pp. 19–24, and the product `J = U(𝔅_β) J¹` is (3.1.14)–(3.1.15), printed p. 95
(PDF p. 107). The groups `U(𝔅) J¹(β, 𝔄_M)` and `U(𝔅) U¹(𝔄)` are those of (5.2.5)(iii), printed
p. 169 (PDF p. 181), and of its form for arbitrary nested orders (5.2.14), printed p. 176
(PDF p. 188). The image `U(𝔅)/U¹(𝔅_M)` of the fine units is a parabolic subgroup of
`U(𝔅_M)/U¹(𝔅_M) = GL(R, k_E)` with unipotent radical `U¹(𝔅)/U¹(𝔅_M)` (proof of (8.3.3),
printed p. 292, PDF p. 304). The descriptions of `P` and of `U(𝔅) U¹(𝔄)` through that parabolic
subgroup and its Levi quotient are derived from the block form of the reduction.
