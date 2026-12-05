# The left and right operators on Matsumoto's set commute

The module `Langlands.Covering.BrylinskiDeligne.MatsumotoExtension.Commutation` proves that,
for simple roots `α` and `β`, the left Weyl operator `λ_α = lamW T hspan α`, covering left
multiplication by `n_α = w_α(1)`, commutes with the right Weyl operator
`ρ_β = rhoW T hspan β`, covering right multiplication by `n_β = w_β(1)` (`lamWFun_rhoWFun`).

## Relation to the source

This is the analogue of the commutation calculation of Matsumoto, *Sur les sous-groupes
arithmétiques des groupes semi-simples déployés*, §7, printed p. 46 (PDF p. 47). There
Matsumoto checks `λ_α ρ_β⁻¹ s = ρ_β⁻¹ λ_α s` at representatives `s` of the orbits, with the
inputs collected in his Lemma 7.2 (printed p. 45, PDF p. 46): (a) a length statement when
`σβ ≠ ±α`, (b) Tits's lemma when `σβ = α`, (c) a Weyl relation and a length drop when
`σβ = -α`, and (d) an identity of Steinberg cocycles. His operators use other conventions:
his `λ_α` covers left multiplication by `w_α(-1)`, and `ρ_β⁻¹` covers right multiplication
by `w_β(-1)` (see `CoverSpace`). His representatives `[x_α(u) w(σ) x_β(v), w̃(σ)]` have
trivial torus part, because he also translates by the torus operators. Here the
representatives keep a general torus coordinate `t`, so the root value `m = α(t̄)` enters
the formulas below.

Matsumoto carries out the calculation only for groups of type `A₁`, `A₂` and `C₂` (printed
p. 45), to prove his Lemma 6.8 on groups of rank one and two. He passes to arbitrary rank
through Lemmas 6.9–6.11 (printed pp. 42–43), which use the subgroups attached to subsets of
the simple roots, the Bruhat cells and the Weyl relations. The module instead carries out the
calculation directly in every rank, at the level of the matrix Chevalley group. Its scope is
a finite reduced root datum whose simple coroots span the cocharacter lattice (the hypothesis
`hspan`, on which the operators of `CoverSpace` depend), integral
Chevalley data `D` over a field `K`, and a torus cover `T` (`TorusCover`) with coefficients in a
commutative group `A`; the main theorem `lamWFun_rhoWFun` holds for all such data. It
uses general forms of the inputs: the positivity statement `isPos_simplePerm_iff` in place
of Lemma 7.2(a); Tits's lemma for `σβ = ±α` (`nsec_conj_of_eq` and `nsec_conj_of_eq_opp` of
`MatrixTits`) and the torus identity `braidSection_lift` of `TorusCover` in place of
Lemma 7.2(b); the data `CaseCData` (`σ s_β = s_α σ` and the signs of the relevant roots) in
place of Lemma 7.2(c); and the lift identities of `RankOneLift` in the case `σβ = -α`.

## Reduction to representatives

`λ_α` intertwines the left translations by the group `U'_α` of positive roots other than `α`
(`lamWFun_lamUFun`, using that `n_α` normalizes `U'_α` into `U⁺`). It commutes with all
right translations by `U⁺` (`lamWFun_rhoUFun`). Symmetrically, `ρ_β` intertwines right
translations by `U'_β` and commutes with left translations by `U⁺` (`rhoWFun_rhoUFun`,
`rhoWFun_lamUFun`). Hence the commutation at a point (`CommAt`) is invariant under these
translations (`commAt_lamUFun`, `commAt_rhoUFun`). By the Bruhat decomposition, every point is
a translate of a point with underlying element `x_α(a) π(t, σ) x_β(c)` (`commAt_of_rep`).

At such a point each operator makes a *move*, of Weyl type or of torus type, computed from
the Bruhat decompositions of `n_α x_α(a) π x_β(c)` and `x_α(a) π x_β(c) n_β`. The left move
is of Weyl type when `a = 0` or `σ⁻¹α` is positive, and of torus type otherwise; the right
move is of Weyl type when `c = 0` or `σβ` is positive, and of torus type otherwise.

- `lamWFun_snd_of_weyl_rep`, `lamWFun_snd_of_torus_rep`, `rhoWFun_snd_of_weyl_rep`,
  `rhoWFun_snd_of_torus_rep`: evaluation of the moves at representatives.
- `decomp_left_weyl`, `decomp_left_torus`, `decomp_right_weyl`, `decomp_right_torus`: after a
  move on one side, the point is again a representative with the same coordinate on the
  other side. The Weyl versions assume `σβ ≠ α` and the torus versions `σβ ≠ -α`.
- `piX_inv_conj_x_of_eq` and its variants: conjugation of `x_{±α}` by `π(t, σ)` when `σβ = ±α`.
  They use Tits's lemma (`nsec_conj_of_eq`, `nsec_conj_of_eq_opp`) and the torus action
  `h x_α(v) h⁻¹ = x_α(α(h) v)` (`rootValue_opp` handles `-α`).
- `decompC_left_torus`, `decompC_right_torus`: the moves of torus type when `σβ = -α`.
- `commAt_of_snd` reduces the comparison of points to their coordinates, since both orders
  cover `n_α g n_β`.

## The three cases

- **Case A**, `σβ ≠ ±α` (`commAt_caseA`). Then `σ⁻¹α ≠ ±β`, so multiplying `σ` by `s_β` on
  the right does not change the sign of `σ⁻¹α`, and multiplying it by `s_α` on the left
  does not change the sign of `σβ` (`isPos_simplePerm_iff`). By the decomposition lemmas,
  the parameters `a` and `c` are also unchanged. So each move has the same type whether it
  is made first or second, and the proof treats the four combinations of types:
  - two Weyl moves: the coordinates agree by `lamX_rhoX` of `CoverMoves`;
  - a left Weyl move and a right torus move: by `lamX_mul_theta`, the left Weyl move commutes
    with right multiplication of `t` by `θ_σ(h̃_β(s))`;
  - a left torus move and a right Weyl move: by `rhoX_mul_left`, the right Weyl move commutes
    with left multiplication of `t` by `h̃_α(s)`;
  - two torus moves: they multiply `t` on the left and on the right, and agree by
    associativity.
- **Case B**, `σβ = α` (`commAt_caseB`). Then `σ s_β = s_α σ`, and both first moves are of
  Weyl type. Put `m = α(t̄)`. Tits's lemma moves `x_α(a)` across `π(t, σ)`: after `λ_α` the
  right parameter becomes `m⁻¹a + c`, and after `ρ_β` the left parameter becomes `a + m c`;
  one vanishes exactly when the other does. If both vanish, both second moves are of Weyl
  type and `lamX_rhoX` applies. Otherwise both are of torus type, multiplying by `h̃_α(s)` on
  the left or by a factor `θ(h̃_β(s))` on the right. They are matched through
  `θ_σ(h̃_β(s)) = h̃_α(s)` (`theta_lift`, the field `braidSection_lift`, the torus part of
  Lemma 7.2(b)), `theta_simple_mul`, `refl_lift_self`, `refl_apply`, the commutation rule
  `mul_lift` and a unit identity.
- **Case C**, `σβ = -α` (`commAt_caseC`). This case is split by whether `a` and `c` vanish
  (`commAt_caseC_zero_zero`, `commAt_caseC_zero_unit`, `commAt_caseC_unit_zero`,
  `commAt_caseC_unit_unit`). The data used about `σ` are collected in `CaseCData`
  (`caseCData_of`): `σ s_β = s_α σ`, the signs of the relevant roots, and `σ s_β (β) = α`.
  The torus identities used are `θ_σ(h̃_β(u)) = h̃_α(u⁻¹)` (`theta_lift_opp`) and, for
  `σ s_β`, `theta_lift`.
  - When `a = c = 0`, all moves are of Weyl type and `lamX_rhoX` applies.
  - When exactly one of `a, c` vanishes, the order that starts with the move on the side of
    the nonzero parameter consists of two moves of torus type, and the other order of two
    moves of Weyl type. For instance, if `a = 0` and `c ≠ 0`, the right torus move turns the
    left parameter into `-m c⁻¹ ≠ 0`, while the left Weyl move replaces `σ` by `s_α σ`, which
    sends `β` to the positive root `α`. The coordinates agree by `theta_lift_opp`,
    `refl_mul_lift`, `lift_mul_mul_lift` (and, when `c = 0`, `theta_lift` and `refl_tl`)
    and the lift identity `lift_identity_c` of `RankOneLift`, a consequence of Steinberg
    cocycle identities used for these zero-parameter branches.
  - When both are units, both first moves are of torus type. Put `m = α(t̄)` and `r = ac - m`.
    After `λ_α` the right parameter becomes `c - m a⁻¹`, and after `ρ_β` the left parameter
    becomes `a - m c⁻¹`; both vanish exactly when `r = 0`.
  - If `r = 0`, that is `c = m a⁻¹`, both second moves are of Weyl type. The coordinates
    agree after transporting the lifts: `theta_lift` for `σ s_β` and `theta_lift_opp` for
    `σ` turn the factors `θ(h̃_β(·))` into lifts at `α`, `refl_lift_self` and
    `refl_mul_lift` move the lifts across `θ_α`, and the remaining units agree by the
    relation `c = m a⁻¹` between the two root parameters.
  - If `r ≠ 0`, all four moves are of torus type. The coordinates agree by
    `theta_lift_opp`, `lift_mul_mul_lift` and the lift identity `lift_identity_d` of
    `RankOneLift`, whose cocycle identity plays the role of Lemma 7.2(d) and whose proof
    uses the Steinberg relation.

`lamWFun_rhoWFun` assembles the cases at representatives and extends to all points by
`commAt_of_rep`.
