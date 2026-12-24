# The full fixer and the `θ`-fixed points of a geometric grading

The module `Langlands.Endoscopy.Weighted.FacetGeometricFixedPoints` states the
reduction of the full fixer of a chart onto the geometric points of the split
group `Γ.S.G` of a standard geometric grading that are fixed by `θ` and by the
twisted Frobenius, `Facet.GeometricPointReductionStatement`. It proves that this
statement implies `Facet.GeometricFixerReductionStatement` of the module
`FacetGeometricFixer` (theorem `Facet.geometricFixerReduction_of_point`). The
module does not prove `GeometricPointReductionStatement`.

## Mathematical origin

In Waldspurger, *Endoscopie et changement de caractéristique*, §2.2, the
group `G̃_v` is the subgroup of the split group `G̃` over `k̄` fixed by the
automorphisms `θ_v(γ) = Ad(v(γ)) ∘ γ` of the tame inertia. Lemme 2.3.1
constructs the homomorphism `π_v`: inclusion into the points of the
Chevalley model over a tame extension, conjugation by `t_{F,v}⁻¹`, and
reduction modulo the maximal ideal. It shows that the image of `π_v` is
`G̃_v`. The Frobenius twist of §2.6 and Lemme 2.7.1 descend this to `k`: on
the full fixer of `v` in `G(F)`, the image is the set of points of `G̃_v`
fixed by the twisted Frobenius. `GeometricPointReductionStatement` states
this reduction with values in the geometric points of the split group, which
is where `π_v` takes its values. `GeometricFixerReductionStatement` states it
with values in the `k̄`-points of the full fixed group `Γ.C`. The two agree
because `Γ.C` represents the fixed subgroup of the action of the `m`-th roots
of unity through `θ` (the field `Γ.fixed`).

## Definitions

In the namespace `GeometricGrading`, for `Γ : GeometricGrading t v w`:

- `Γ.FixedPoints` is the set of geometric points `z` of `Γ.S.G` with
  `Γ.S.autPoints Γ.θ z = z` and `Γ.twistPoints (Frob • z) = z`, where `Frob`
  is the arithmetic Frobenius of `k̄` over `k`.

`Chart.Coordinates.PointReduction f Γ`, for coordinates `f : C.Coordinates` of
a chart `C` and a geometric grading `Γ`, is a structure with the fields:

- `red : C.fixer v →* GeometricLie.Points (AlgebraicClosure k) Γ.S.G`;
- `range`: the range of `red` is `Γ.FixedPoints`;
- `kerOpen`: the kernel of `red`, as a set of rational points of `C.G`, is
  open in `rationalPointTopology F C.G.X` (a local instance of the module);
- `equivariant`: for each depth `d`, each `g` in the full fixer and lattice
  elements `X`, `Y` with `Y = g • X` whose leading terms lie in the common
  grade `t.grade v d`, `Γ.S.expand (f.leading v d Y)` is the adjoint action
  of `red g` on `Γ.S.expand (f.leading v d X)`.

`GeometricPointReductionStatement.{i,x,y,r,u}` has the hypotheses of
`GeometricFixerReductionStatement`: a based datum `D`, sets of indices `W`
and `R`, a finite residue field `k` of a nonarchimedean local field `F` with
tame frame and grading, a chart `C : Chart R P`, words `w : Words W`, a
transport `t : Transport R k` and a toral point `v`, with
`WaldspurgerGood N (ringChar k)`, `Module.finrank ℤ D.X ≤ N`,
`C.NormalizedBy w`, `C.Realizes t`, `t.Position v`, and root values
`v (D.datum.root a)` of denominator prime to the residue characteristic for
all `a : R`. For coordinates `f : C.Coordinates` and every standard geometric
grading `Γ : GeometricGrading t v w` it asserts `Nonempty (f.PointReduction Γ)`.

## Lemmas on the fixed group

- `comp_θ_eq_iff`: a `k̄`-point `z` of the base change of `Γ.S.G` satisfies
  `z ≫ θ = z` exactly when `z = c ≫ Γ.j` for a `k̄`-point `c` of `Γ.C`. The
  field `Γ.fixed` says that `Γ.j` represents the fixed subgroup of the
  roots-of-unity action, and `FiniteOrderAction.rootsAction_fixedSubgroup`
  identifies that subgroup with the points fixed by `θ` itself.
- `autPoints_θ_eq_iff`: the same on geometric points of `Γ.S.G`, through
  `Lie.affineBaseChangeEquiv`: `Γ.S.autPoints Γ.θ z = z` exactly when
  `z = Γ.fixedPoint c` for some `c`.
- `fixedPoint_injective`: `Γ.fixedPoint` is injective. Composition with
  `Γ.j` is injective on points, since `Γ.j` represents a subgroup functor
  (`IsRepresentedBy.pointsEquiv`), and `Lie.affineBaseChangeEquiv` is a
  bijection.
- `autPoints_fixedPoint`: every `Γ.fixedPoint c` is fixed by `θ`.
- `fixedPoint_mem_fixedPoints_iff`: `Γ.fixedPoint c ∈ Γ.FixedPoints` exactly
  when `Γ.TwistFixed c`.

## Proof of `geometricFixerReduction_of_point`

Given the hypotheses, `GeometricPointReductionStatement` gives a point
reduction `π`. Each `π.red g` lies in `Γ.FixedPoints` by the field `range`. So
it is fixed by `θ`, and by `autPoints_θ_eq_iff` it equals `Γ.fixedPoint c`
for some `c`. Define `ρ g` to be such a `c`, chosen once for each `g`. Then
`Γ.fixedPoint (ρ g) = π.red g`. Since `Γ.fixedPoint` is an injective
homomorphism, `ρ` is a monoid homomorphism and has the same kernel as
`π.red`; this gives the open kernel. A point `c` lies in the range of `ρ`
exactly when `Γ.fixedPoint c` lies in the range of `π.red`, which is
`Γ.FixedPoints`. By `fixedPoint_mem_fixedPoints_iff`, this holds exactly when
`Γ.TwistFixed c`. The equivariance of `ρ` is that of `π`, after rewriting
`Γ.fixedPoint (ρ g)` as `π.red g`. The proof uses no universe-specific
step, so it holds at all universe levels `i x y r u`.
