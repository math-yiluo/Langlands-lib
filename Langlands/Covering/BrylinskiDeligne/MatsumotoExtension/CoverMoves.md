# The Weyl moves on the lifted Weyl coordinates

The module `Langlands.Covering.BrylinskiDeligne.MatsumotoExtension.CoverMoves` proves the
identities between the coordinate moves `lamX` and `rhoX` of
`Langlands.Covering.BrylinskiDeligne.MatsumotoExtension.CoverSpace`. These are needed when
the left and right Weyl operators `λ_α` and `ρ_β` of `CoverSpace` act on the coordinates
`(t, σ) ∈ H × W` by Weyl moves, in the commutation proved in `Commutation`: in the case
`σβ ≠ ±α` and in the coordinate parts of the other cases. This is the analogue of
Matsumoto's calculation in *Sur les sous-groupes arithmétiques des groupes semi-simples
déployés*, §7, printed p. 46, for operators with the conventions of `CoverSpace`.

## Sign bookkeeping in the Weyl group

- `isPos_simplePerm_iff`: a simple reflection `s_α` preserves the sign of every root other
  than `±α`.
- `coe_inv_mul_wsimple`, `coe_wsimple_mul`: evaluation of `(s_α σ)⁻¹` and `σ s_β` at roots.
- `isPos_inv_wsimple_mul_self`, `isPos_mul_wsimple_self`: multiplying by `s_α` on the left
  flips the sign of `σ⁻¹(α)`, and multiplying by `s_β` on the right flips the sign of
  `σ(β)`.
- `wsimple_conj_opp`: if `σβ = -α`, then `σ s_β = s_α σ`.

## Torus identities

- `theta_eq_refl_mul_of_not_isPos`: if `σ⁻¹(α) < 0`, then `θ_σ = θ_α θ_{s_α σ}`. This is the
  braid section with `s_α σ` shorter than `σ`.
- `refl_tl`: `θ_α(h̃_α(-1)) = h̃_α(-1)`, from `refl_lift_self`.

## Commutation of the moves

- `rhoX_mul_left`: the right move commutes with left multiplication of the torus coordinate.
  The right move only multiplies `t` on the right.
- `lamX_mul_theta`: the left move commutes with right multiplication by `θ_σ(z)`, where `σ` is
  the Weyl coordinate. After the move the factor becomes `θ_{σ'}(z)`, with `σ'` the new Weyl
  coordinate. When `σ⁻¹(α) > 0` this is `θ_α θ_σ = θ_{s_α σ}`. Otherwise
  `theta_eq_refl_mul_of_not_isPos` and `refl_refl` (`θ_α² = Ad(h̃_α(-1))`) absorb the
  correction `h̃_α(-1)` of the left move. This lemma is used in `Commutation` for a left Weyl
  move combined with a right torus move; it is not used in `lamX_rhoX`.
- `lamX_rhoX`: `lamX α ∘ rhoX β = rhoX β ∘ lamX α` on all coordinates `(t, σ)`. The Weyl
  coordinates agree by associativity, `s_α (σ s_β) = (s_α σ) s_β`. Write `h̃_γ(-1)` for
  `T.tl γ`. For the torus coordinates the proof distinguishes three cases.
  - `σβ = α`. Both first moves take their positive branches, and both second moves their
    negative branches (`isPos_inv_wsimple_mul_self`, `isPos_mul_wsimple_self`). The two torus
    coordinates are `θ_α(t) h̃_α(-1)` and `θ_α(t) θ_τ(h̃_β(-1))` with `τ = s_α σ s_β`. Since
    `τβ = α`, `theta_lift` gives `θ_τ(h̃_β(-1)) = h̃_α(-1)`.
  - `σβ = -α`. Both first moves take their negative branches, and both second moves their
    positive branches. The two torus coordinates are `θ_α(t θ_{σ s_β}(h̃_β(-1)))` and
    `θ_α(t) h̃_α(-1)`. Since `σ s_β β = α`, `theta_lift` gives `θ_{σ s_β}(h̃_β(-1)) = h̃_α(-1)`,
    and `refl_tl` gives `θ_α(h̃_α(-1)) = h̃_α(-1)`.
  - `σβ ≠ ±α`. Neither move changes the sign that governs the other (`isPos_simplePerm_iff`).
    If `σβ > 0`, both orders give the same expression. If `σβ < 0` and `σ⁻¹α > 0`, the
    torus coordinates are `θ_α(t θ_{σ s_β}(h̃_β(-1)))` and `θ_α(t) θ_{s_α σ s_β}(h̃_β(-1))`,
    which agree by `theta_simple_mul` (`θ_{s_α σ s_β} = θ_α θ_{σ s_β}`, since
    `(σ s_β)⁻¹ α > 0`). If both signs are negative, the coordinates are
    `θ_α(t θ_{σ s_β}(h̃_β(-1))) h̃_α(-1)` and `θ_α(t) h̃_α(-1) θ_{s_α σ s_β}(h̃_β(-1))`;
    `theta_eq_refl_mul_of_not_isPos` writes `θ_{σ s_β} = θ_α θ_{s_α σ s_β}`, and `refl_refl`
    turns `θ_α²(y) h̃_α(-1)` into `h̃_α(-1) y` for `y = θ_{s_α σ s_β}(h̃_β(-1))`.
