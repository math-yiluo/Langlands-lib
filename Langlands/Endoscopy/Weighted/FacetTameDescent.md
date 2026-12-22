# Tame descent from one chart-free residual model

This module reduces `TameDescentStatement K K'` of `FacetModelTame` to three
statements about a single chart: the existence of a residual model that
depends on no chart, the reduction of the full fixer of one chart onto that
model, and the split clause. It states the three statements and does not
prove them; its theorem `tameDescent_of_model` is the reduction.

## Mathematical origin

In Waldspurger, *Endoscopie et changement de caractéristique*, the residual
group at a point `v` of the apartment is built from the descent data alone.
Over the algebraic closure of the residue field `k` it is the fixed group of
the automorphism `θ_v(γ) = Ad(v(γ)) ∘ γ` of the split group (§2.2), where
`γ` is a generator of the tame inertia; the Frobenius twist of §2.6 gives its
form `G_{d,v}` over `k`. In §2.7.1 the reductive quotient of the special
fibre of the integral model of the full fixer of `v` is identified with
`G_{d,v}`, so the full fixer of the point reduces onto the rational points of
`G_{d,v}`. The descent data are shared by the two charts of
`TameDescentStatement`: both realize the same transport `t`, both are
normalized by the same words `w`, and the position `v` is common. One model
built from `(t, v, w)` therefore serves both charts, although they live over
local fields in different universes `u` and `u'`.

## Model conditions

`TameModelCondition` is a family of conditions `G.holds w L`, one for each
based datum `D`, sets of indices `W` and `R`, finite field `k`, transport
`t : Transport R k`, position `v`, words `w : Words W`, residual group
`M : Residual t v` and grading `L : M.Grading`. No local field and no chart
enter it. Such a condition is meant to say that `L` is the Frobenius descent
of the cyclic grading of the split group given by `(t, v, w)`, with `M.H`
the rational points of the full fixed group. The axioms of
`Residual.Grading` alone do not determine the group `L.C` from the Lie data
of `L`; a condition that serves `TameChartStatement` has to fix the cyclic
action at the level of groups.

## Statements

All three statements have the hypotheses of `TameDescentStatement` for one
chart `C` over a local field `F` in the universe `u`: the bound
`WaldspurgerGood N (ringChar k)`, the rank bound
`Module.finrank ℤ D.X ≤ N`, `C.NormalizedBy w`, `C.Realizes t`,
`t.Position v`, and residue characteristic prime to the denominators of all
values `v (root a)` for `a ∈ R`.

- `TameModelStatement G`: some residual group `M : Residual t v` and some
  grading `L : M.Grading` satisfy `G.holds w L`. The chart is a hypothesis
  only; the condition on the model does not mention it.
- `TameChartStatement G K`: for all coordinates `f` of `C` and every
  `L : M.Grading` with `G.holds w L`, there is a reduction
  `U : f.Reduction M` of the full fixer of `C` at `v` onto `M` with
  `K.holds f U L`. A reduction is a surjective homomorphism with open kernel
  under which the leading terms in the common grades transform through the
  action of `M.H`.
- `TameSplitStatement G`: if the torus of `C` contains a maximal split torus
  of `C.G` over `F`, in the words of the split clause of
  `TameDescentStatement`, then every `L : M.Grading` with `G.holds w L`
  satisfies `Grading.Split`.

## Theorem

`tameDescent_of_model G K K'`: `TameModelStatement G` and
`TameSplitStatement G` in the universe `u`, `TameChartStatement G K` and
`TameChartStatement G K'` imply `TameDescentStatement K K'`. The proof
takes `M` and `L` from the model statement applied to the first chart `C`,
the reductions `U` and `V` from the chart statement applied to `C` and to
the second chart `E` in its own universe `u'`, and the split clause from the
split statement for `C`.
