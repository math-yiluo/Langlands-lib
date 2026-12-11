# The cyclic action and twisted centralizers of Levi norms

Let `D` be an unramified similitude datum over a characteristic-zero nonarchimedean local field
`F`, with cyclic étale algebra `L`, generator `σ` of order `d = D.degree`, upper similitude group
`G_L = D.upper.G` and cyclic action `θ = D.action` on `G_L`, which applies `σ` entrywise to the
matrix and to the multiplier. Let `P` be a standard Levi shape of the base model and
`PL = D.upperLeviShape P` its scalar extension, with Levi subgroups `M = D.base.standardLevi P`
and `M_L = D.upper.standardLevi PL`.

The descent of twisted orbital integrals to a standard Levi (Labesse, Astérisque 257 (1999),
pp. 90–91) uses that `θ` is a homeomorphism of `G_L`, and that for an element `δ` of `M_L`
whose norm is regular semisimple, the twisted centralizer `{x : x⁻¹ δ θ(x) = δ}` of `δ` in
`G_L` lies in `M_L`. This module proves both facts.

## Continuity of the cyclic action

- `continuous_matrixAction`: the entrywise action of `σ` on the upper matrix algebra
  `R_L = ∀ w, Matrix (Fin n) (Fin n) (B w)` is continuous. Each entry is the coefficient action
  of `σ`, continuous by `continuous_coefficientAction` of
  `Langlands.BaseChange.Unitary.SimilitudeNormPairConstantTerm.ActionLevel`.
- `continuous_ambientAction`: hence so is the action on the units `R_Lˣ`, for the topology of
  units (both the value and the inverse are continuous).
- `continuous_generatorUnits`: `σ` acts continuously on `Lˣ`, since every `F`-algebra
  automorphism of `L` is continuous (`D.extension.continuous_algEquiv`).
- `continuous_action` (for `n ≠ 0`): `θ` is continuous on `G_L`, whose topology is induced from
  the product of the ambient units and `Lˣ`; the matrix and multiplier of `θ(g)` are the actions
  on those of `g` (`action_matrixUnit`, `action_multiplier`).
- `continuous_action_pow`: every power `θ^j` is continuous.
- `action_symm_eq_pow`: `θ⁻¹ = θ^(d-1)`, from `θ^d = 1` (`action_period`) and `d ≥ 1`.
- `actionHomeomorph`: `θ` as an automorphism of topological groups `G_L ≃ₜ* G_L`, whose inverse
  is continuous as the power `θ^(d-1)`; `actionHomeomorph_apply` records that it applies `θ`.

## Twisted centralizers of Levi norms

- `leviAction_val`: the cyclic action `D.leviAction P` on `M_L` is the restriction of `θ`.
- `baseChange_mem_upperLevi`: base change `D.baseChange` maps `M` into `M_L`. The entries of the
  base-changed matrix are the images of those of the base matrix under the coefficient
  extension (`coefficientExtend_apply`), so the off-block entries stay zero
  (`mem_leviSubgroup_iff_offBlock_eq_zero`).
- `commute_norm_of_mem_twistedCentralizer`: an element `x` of the twisted centralizer of
  `δ ∈ G_L` has matrix commuting with that of the norm `N(δ)`. Indeed
  `X⁻¹ Δ θ(X) = Δ` for the matrices `X`, `Δ` of `x`, `δ`, and the ordered norm of a twisted
  conjugate is the conjugate of the ordered norm (`orderedNorm_twistedConj`, with
  `θ^d = 1` by `ambientAction_period`), so `X⁻¹ N(Δ) X = N(Δ)`; the matrix of `D.norm δ` is the
  ordered norm (`norm_matrixUnit`).
- `mem_upperLevi_of_mem_twistedCentralizer`: let `γ ∈ M` be regular semisimple in the base group
  and `δ ∈ M_L` with `D.IsLeviNormOf P γ δ`, that is, the multipliers match and
  `h · bc(γ) · h⁻¹ = N(δ)` for an ambient unit `h` that is block diagonal in every component.
  Then every `x` in the twisted centralizer of `δ` in `G_L` lies in `M_L`.

  Proof. `X` commutes with `h · bc(γ) · h⁻¹`, so `h⁻¹ X h` commutes with the matrix of
  `bc(γ)`. In each component `w`, that matrix is block diagonal (`baseChange_mem_upperLevi`),
  the Levi embedding of a block-diagonal unit `m`, and regular semisimple
  (`regular_baseChange` of `Langlands.BaseChange.Unitary.SimilitudeRegularCentralizers`). An
  element commuting with a regular semisimple block-diagonal element is block diagonal
  (`mem_leviSubgroup_of_commute_regular`), so the `w`-component of `h⁻¹ X h` is block
  diagonal, and so is that of `X = h (h⁻¹ X h) h⁻¹`.
- `map_twistedCentralizer_leviAction_eq`: under the same hypotheses, the image in `G_L` of the
  twisted centralizer of `δ` in `M_L`, for the restricted action `D.leviAction P`, is the
  twisted centralizer of `δ` in `G_L` for `θ`. One inclusion holds because the action on `M_L`
  is the restriction of `θ` (`leviAction_val`); the other is
  `mem_upperLevi_of_mem_twistedCentralizer`.
