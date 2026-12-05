# Torus operators and the rank-one relations in Matsumoto's extension

The module `Langlands.Covering.BrylinskiDeligne.MatsumotoExtension.TorusOperators` lifts the
torus to the left group `L = leftGroup D T hspan` of Matsumoto's set. It proves the relations
of the rank-one subgroups in `L` that the computation of the torus defect needs. They
correspond to Matsumoto's operators `λ_α` and `λ(h)` in *Sur les sous-groupes
arithmétiques des groupes semi-simples déployés*, §6 (defined on printed p. 40, with their
relations in Lemma 6.7, printed pp. 40–41), and to the relations of Lemma 6.5 (printed
p. 38) on the torus cover. Here `λ_α` covers left multiplication by `n_α = w_α(1)`, whereas
Matsumoto's `λ_α` covers left multiplication by `w_α(-1)`; see the page of `CoverSpace`.
Likewise the torus operators `θ_α = refl α` play the role of the inverses of Matsumoto's
operators of Lemma 6.5(a), with the correction factor on the other side; see the page of
`TorusCover`.

## The operators `λ(z)`

For `z` in the torus cover `H`, `lamTFun T z` multiplies a point `(g, (t, σ))` to
`(z̄ g, (z t, σ))`, where `z̄ = D.torusHom (T.proj z)`. It is a well-defined operation on
Matsumoto's set because `bruhatN` is multiplied by torus elements (`bruhatN_torus_mul`). It
is multiplicative and sends `incl a` to the action of `a` (`lamTFun_mul`, `lamTFun_one`,
`lamTFun_incl`). As a permutation it is `lamT T z` (`lamT_apply`, `lamT_mul`, `lamT_incl`).

- `rhoWFun_lamTFun`, `lamT_commute_rightGens`, `lamT_commute_rightGroup`: `λ(z)` commutes with
  the right operators. The right moves change `t` only on the right (`rhoX_mul_left`), and the
  right torus moves are read off from the Bruhat factor, which is multiplied by `z̄` on the left.
- `lamT_mem_leftGroup`: `λ(z)` lies in `L`. The translation by `z̄` is covered by some `l ∈ L`
  (`chevSub_le_leftTranslations`), so `l⁻¹ λ(z)` sends the base point into its own fibre, and
  there is `a ∈ A` with `(l⁻¹ λ(z))(s₀) = a • s₀`. The quotient `e = a⁻¹ · l⁻¹ λ(z)` fixes the
  base point and commutes with every element of the right group, since `l`, `a` (both in `L`)
  and `λ(z)` (`lamT_commute_rightGroup`) do. The right group is transitive, so `e = 1` by
  `eq_one_of_commute_of_fixes` of `CommutingActions`, which applies to a single permutation and
  does not presuppose that `e` lies in `L`. Hence `λ(z) = l · a ∈ L`.

## The rank-one relations

Let `α` be a simple root.

- `lamWFun_lamTFun`: `λ_α λ(z) = λ(θ_α z) λ_α`. Conjugation by `n_α` on the Bruhat factor is
  covered by `θ_α` (`torusHom_proj_refl_mul_wn`). Both the Weyl moves (`lamX_mul_left`) and the
  torus moves commute with left multiplication of `t`, after `θ_α` is applied.
- `lamTFun_lamUFun`: `λ(z) λ(u) = λ(z̄ u z̄⁻¹) λ(z)` for `u ∈ U⁺`.
- `lamW_mul_self`: `λ_α² = λ(h̃_α(-1))`.
- `lamW_lamU_lamW`: for a unit `t`,
  `λ_α λ(x_α(t)) λ_α = λ(x_α(-t⁻¹)) λ(h̃_α(-t⁻¹)) λ_α λ(x_α(-t⁻¹))`.
  This is the lift of the rank-one identity
  `n_α x_α(t) n_α = x_α(-t⁻¹) h_α(-t⁻¹) n_α x_α(-t⁻¹)`.

The last two relations are equalities in `L`. Since `L` acts freely (an element of `L` is
determined by its value at one point: `eq_of_apply_eq_leftGroup`, from `eq_of_apply_eq` of
`CommutingActions`), it suffices to compare both sides at one point, `onePoint = (1, (1, 1))`. There the moves are explicit: `lamWFun_onePoint` and
`lamX_one_one` give the Weyl move at the identity, and the Bruhat factor of
`n_α x_α(t) n_α` comes from `wn_mul_x`. The auxiliary lemmas are `corootChar_mul'`,
`piX_one_one`, `not_isPos_inv_wsimple` and `x_mem_posSub_simple`.
