# Geometric fibres of a semistable curve

`Langlands.AbelianScheme.SemistableCurveGeometricFibreStatement` says that
the fibre of a semistable curve over any geometric point, with any
algebraically closed field, is a semistable curve over that field. The module
states the proposition and does not prove it.

## Statement

The universe is `u`. For schemes `S` and `X`, a morphism `x : X ⟶ S` with
`IsSemistableCurve x` (`Langlands/AbelianScheme/SemistableCurve.lean`), an
algebraically closed field `k` and a morphism `t : Spec k ⟶ S`, the second
projection `pullback.snd x t : X ×_S Spec k ⟶ Spec k` satisfies
`IsSemistableCurveOverField`: the fibre is reduced, connected and of
dimension one, and each of its points is a smooth point (formally smooth
stalk map) or an ordinary double point.

`IsSemistableCurve x` requires these conditions only for the fibres over the
geometric points `geometricPointAt S s`, given by the chosen algebraic
closure `AlgebraicClosure (S.residueField s)` of each residue field. The
proposition extends them to every algebraically closed field over `S`, for
example to the algebraic closure of the residue field of a local ring `V`
used by `Langlands.AbelianScheme.geometricSpecialPoint V`.

## Relation to the sources

Bosch, Lütkebohmert and Raynaud, *Néron Models* (1990), registered as
`bosch-lutkebohmert-raynaud-1990-neron-models`, §9.2, Definition 6 (printed
pp. 245–246, PDF pp. 252–253), imposes the conditions on the fibres over all
geometric points of `S`. They do not depend on the algebraically closed
field: a morphism `t : Spec k ⟶ S` with image `s` factors through
`Spec κ(s)`, and the extension `κ(s) → k` factors through an algebraic
closure `κ(s)‾ → k` because `k` is algebraically closed, so the fibre over
`t` is the base change of the fibre over `κ(s)‾` along the extension `κ(s)‾ ⊆ k` of
algebraically closed fields. Such a base change preserves the conditions:

- reducedness, because `κ(s)‾` is perfect, and connectedness, because a
  connected scheme over an algebraically closed field is geometrically
  connected;
- the dimension of a scheme of finite type over a field, which is invariant
  under field extension;
- smoothness at the points over smooth points;
- ordinary double points: a point over an ordinary double point `z`, whose
  residue field is `κ(s)‾`, is the unique point over `z`, and the completion
  of its local ring is
  `κ(s)‾[[u, v]]/(uv) ⊗̂ k ≅ k[[u, v]]/(uv)`.

Every point of the base-changed fibre lies over a smooth point or over an
ordinary double point, so it is a smooth point or an ordinary double point.
