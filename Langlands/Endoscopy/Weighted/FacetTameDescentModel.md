# The descended geometric model and the geometric compatibility

This module makes the chart-free model condition of `FacetTameDescent`
concrete through the geometric cyclic gradings of `FacetGeometricGrading`,
and defines the compatibility `geometricCompatibility` of a chart reduction
with a residual grading. It states three statements about geometric gradings
and does not prove them; its theorems reduce
`TameDescentStatement geometricCompatibility geometricCompatibility` of
`FacetModelTame` to these three statements and the split clause
`GeometricSplitStatement`, which names `TameSplitStatement geometricModel`
of `FacetTameDescent`.

## Mathematical origin

In Waldspurger, *Endoscopie et changement de caractéristique*, the residual
group at a point `v` of the apartment is the fixed group of the automorphism
`θ_v(γ) = Ad(v(γ)) ∘ γ` of the split group over the algebraic closure of the
residue field `k` (§2.2), where `γ` generates the tame inertia and `v(γ)` is
the point of the split torus given by `v` and the roots of unity. The
Frobenius twist of §2.6 gives its form `G_{d,v}` over `k`, and by §2.7.1 the
full fixer of `v` reduces onto the rational points of `G_{d,v}`. In Fintzen's
construction of the cyclic grading the automorphism is
`θ = ϑ ∘ Ad(λ(ζ))`, with `ϑ` a pinned automorphism and `λ(ζ)` a point of the
split torus.

A `GeometricGrading t v w` (module `FacetGeometricGrading`) records the split
group `Γ.S.G` over `k`, the automorphism `Γ.θ` of its base change to the
algebraic closure, the full fixed group `Γ.C` of the induced action of the
`m`-th roots of unity, the identification `Γ.grade` of graded Lie pieces with
the inertia-fixed coordinates `t.geometricGrade v d`, and the Frobenius twist
`Γ.twistPoints`, the composite of the lift of a based automorphism
`Γ.twist` and conjugation by `Γ.conj`. Its conditions on `θ` and on the
twist concern the Lie algebra (`grade`, `frobeniusLie`) and the relation
between `θ` and the twist (`frobeniusPoints`). The Lie algebra alone does not
determine an automorphism of the group: in characteristic `p` the
automorphism of the split torus `G_m × G_m` given by the matrix
`[[1, p], [0, 1]]` on characters has the identity as differential. The full
fixed group, and with it the target of the reduction, depends on `θ` as an
automorphism of the group. The condition `GeometricGrading.Standard` fixes
`θ` and the twist on the split torus at the level of points. On a split
reductive group an automorphism that preserves the split torus is determined
by its restriction to the torus and its differential on the root spaces,
since it maps root groups to root groups by linear maps.

## Standard geometric gradings

Let `Γ : GeometricGrading t v w`, and write `kbar` for the algebraic closure
of `k`. Torus points are the points
`h : Lie.AffinePoints Γ.S.p.toSplitPinning.torus.toGrp kbar` of the split
torus, mapped to the group by `Γ.S.point`; the value of a character `χ` of
`D.X` at `h` is `Lie.characterValue (Γ.S.L.weight χ) h`.

- `Γ.InertiaTorus`: there is a tame operator `τ` with trivial Galois part
  (`τ.gamma = 1`) such that `θ` maps every torus point `h` to a torus point
  `h'` with `χ(h) = (t.weight τ χ)(h')` for every character `χ`. This is the
  action of the inertia on the torus through the transport. The operator `τ`
  is existential, so the condition leaves open the sign convention relating
  the degree of `θ` to the depth; the field `grade` of `Γ` constrains the
  differential of `θ` on the torus.
- `Γ.FrobeniusTorus`: the twisted Frobenius, the twist `Γ.twistPoints`
  applied after the arithmetic Frobenius `arithmeticFrobenius k`, maps every
  torus point `h` to a torus point `h'` with
  `Frob(χ(h)) = (t.weight (frobeniusOperator k) χ)(h')` for every `χ`. This
  is the group-level form of the field `frobeniusLie`, through which the
  twisted Frobenius acts on coordinates by `t.frobenius (frobeniusOperator k)`.
- `Γ.Standard` is the structure with the two fields `inertia` and
  `frobenius`. In Fintzen's `θ = ϑ ∘ Ad(λ(ζ))` the factor `Ad(λ(ζ))` is
  trivial on the split torus and `ϑ` acts on it through the inertia action on
  characters; conjugation by a point of the split torus is likewise trivial
  on the torus.

## Model condition and compatibility

- `geometricModel : TameModelCondition`: `geometricModel.holds w L` says that
  there is a standard `Γ : GeometricGrading t v w` such that
  `L.Descends Γ`. `Residual.Grading.Descends` (module
  `FacetGeometricGrading`) asks for an isomorphism of the base change of
  `L.G` with the geometric group that carries the graded Lie maps of `L` to
  `Γ.S.expand`, the full fixed group with its inclusion to `Γ.C` with
  `Γ.j`, and the Frobenius of `L.G` to the twisted Frobenius. No chart
  enters.
- `geometricCompatibility : TameCompatibility`: for a chart `C`, coordinates
  `f`, a reduction `U` and a grading `L`, `geometricCompatibility.holds f U L`
  says that there are words `w : Words W` with `C.NormalizedBy w` and a
  `Γ : GeometricGrading t v w` with `L.Descends Γ`. The reduction `U` does
  not enter. The declaration is universe polymorphic in the universe of the
  local field, so one declaration serves both charts of
  `TameDescentStatement`.

## Statements

All three statements have the hypotheses of `TameDescentStatement` for one
chart `C` over a local field `F` in the universe `u`: the bound
`WaldspurgerGood N (ringChar k)`, the rank bound
`Module.finrank ℤ D.X ≤ N`, `C.NormalizedBy w`, `C.Realizes t`,
`t.Position v`, and residue characteristic prime to the denominators of all
values `v (root a)` for `a ∈ R`. These are the hypotheses of
`GeometricGradingStatement`.

- `StandardGeometricGradingStatement`: there is a standard
  `Γ : GeometricGrading t v w`. It strengthens `GeometricGradingStatement`,
  which asks only for some geometric grading.
- `GeometricDescentStatement`: every `Γ : GeometricGrading t v w` is
  descended by a grading `L : M.Grading` of some residual group
  `M : Residual t v`. This is the Frobenius descent of §2.6: the twisted
  Frobenius defines a form of the split group over `k`, the relation
  `frobeniusPoints` descends the action of the roots of unity, and `M.H` is
  the group of rational points of the descended full fixed group.
- `GeometricReductionStatement`: for all coordinates `f` of `C`, every
  standard `Γ : GeometricGrading t v w` and every grading `L : M.Grading`
  with `L.Descends Γ`, there is a reduction `f.Reduction M` of the full fixer
  of `C` at `v` onto `M`. This is the reduction of §2.7.1.

`GeometricSplitStatement` is `TameSplitStatement geometricModel` of
`FacetTameDescent`, named here: if the torus of `C` contains a maximal split
torus of `C.G` over `F`, every grading `L : M.Grading` that descends a
standard geometric grading satisfies `Grading.Split`.

## Theorems

- `geometricModel_of_pieces`: `StandardGeometricGradingStatement` and
  `GeometricDescentStatement` imply `TameModelStatement geometricModel`. The
  proof descends a standard geometric grading.
- `geometricChart_of_reduction`: `GeometricReductionStatement` implies
  `TameChartStatement geometricModel geometricCompatibility`. Given `L` with
  `geometricModel.holds w L`, the reduction comes from the standard grading
  that `L` descends, and the words `w` normalize the chart by hypothesis, so
  `geometricCompatibility` holds for every reduction.
- `tameDescent_of_geometric`: `StandardGeometricGradingStatement`,
  `GeometricDescentStatement` and `GeometricSplitStatement` in the
  universe `u`, and `GeometricReductionStatement` in the universes `u` and
  `u'`, imply
  `TameDescentStatement geometricCompatibility geometricCompatibility` for
  charts over local fields in the universes `u` and `u'`. The proof applies
  `tameDescent_of_model` of `FacetTameDescent` to the two theorems above.
