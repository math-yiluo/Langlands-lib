# The reduction of the full fixer through an integral model at the origin

The module `Langlands.Endoscopy.Weighted.FacetOriginReduction` splits
`Facet.GeometricPointReductionStatement` of the module
`FacetGeometricFixedPoints` into eight statements about the integral models at
the origin of the module `FacetOriginModel`. Its theorem
`Facet.geometricPointReduction_of_origin` proves that the eight statements
together imply `GeometricPointReductionStatement`. The module does not prove any
of the eight statements.

## Mathematical origin

The statements follow Waldspurger, *Endoscopie et changement de
caractéristique*, §2.3 and §2.6–2.7 (PDF pp. 19 and 24–25). There the
homomorphism `π_v` on the points at a point `v` of the apartment is conjugation by
`t_{F,v}⁻¹` into the Chevalley model at the origin followed by reduction.
Lemme 2.3.1 identifies its image with the inertia-fixed points `G̃_v` of the
split group, through the automorphisms `θ_v(γ) = Ad(v(γ)) ∘ γ`, and the Frobenius
twist of §2.6 with Lemme 2.7.1 descends the image to `k`. In the Library's
formulation, the inertia action is the automorphism `θ` of a standard geometric
grading, and the Frobenius action is the twisted Frobenius
`GeometricGrading.twistPoints` composed with the arithmetic Frobenius. The
existence statements cover the inputs that Waldspurger takes for granted: the
Chevalley model, and the element `t_{F,v}`.

## Statements

All eight statements are universe-polymorphic `Prop`-valued definitions in the
namespace `Langlands.Endoscopy.Weighted.Facet`. Several of them carry the
hypotheses of `GeometricPointReductionStatement`: the prime condition
`WaldspurgerGood N (ringChar k)` with `Module.finrank ℤ D.X ≤ N`, a chart
normalized by the words (`C.NormalizedBy w`) realizing the transport
(`C.Realizes t`), a position `t.Position v`, root values of `v` with denominators
prime to the characteristic, and a standard geometric grading
`Γ : GeometricGrading t v w` (`Γ.Standard`). They are called "the reduction
hypotheses" below.

- `OriginModelExistenceStatement`: under `WaldspurgerGood N (ringChar k)` and
  `Module.finrank ℤ D.X ≤ N`, a chart `C` with `C.NormalizedBy w` has an
  integral model at the origin `C.OriginModel S` for every split chart `S` with
  `S.NormalizedBy w`.
- `ShiftExistenceStatement`: under the same prime condition, if the denominator
  of `v(a)` is prime to the characteristic for every root `a` of `R`, then some
  torus point `h` of the chart over the separable closure satisfies
  `C.Shift v h`.
- `OriginFixerIntegralStatement`: for every integral model `M : C.OriginModel S`
  and every `h` with `C.Shift v h`, the full fixer is contained in the integral
  subgroup: `C.fixer v ≤ M.integral h`.
- `OriginInertiaFixedStatement`: under the reduction hypotheses, for
  `M : C.OriginModel Γ.S`, `h` with `C.Shift v h` and
  `hle : C.fixer v ≤ M.integral h`, every reduction
  `M.fixerReduction h hle g` is fixed by `Γ.S.autPoints Γ.θ`.
- `OriginFrobeniusFixedStatement`: in the same situation, every reduction `z`
  satisfies `Γ.twistPoints (arithmeticFrobenius k • z) = z`.
- `OriginEquivariantStatement`: for `M : C.OriginModel S`, `h` with
  `C.Shift v h` and `hle`, coordinates `f : C.Coordinates`, a depth `d`, a point
  `g` of the full fixer and lattice vectors `X Y : f.lattice v d` with
  `Y.val = g.val • X.val` whose leading terms lie in `t.grade v d`,
  `S.expand (f.leading v d Y)` is the image of `S.expand (f.leading v d X)` under
  the adjoint action of `M.fixerReduction h hle g`.
- `OriginKernelOpenStatement`: for `M`, `h` with `C.Shift v h` and `hle`, the
  kernel of `M.fixerReduction h hle`, mapped into the rational points of `C.G`,
  is open for the topology `rationalPointTopology F C.G.X`.
- `OriginSurjectiveStatement`: under the reduction hypotheses, for
  `M : C.OriginModel Γ.S`, `h` with `C.Shift v h` and `hle`, every point of
  `Γ.FixedPoints` is `M.fixerReduction h hle g` for some `g` in the full fixer.

## The proof of `geometricPointReduction_of_origin`

Take the data of `GeometricPointReductionStatement`: the reduction hypotheses,
coordinates `f` and a standard geometric grading `Γ`. The field `Γ.norm` says
that the split chart `Γ.S` is normalized by the words, so
`OriginModelExistenceStatement` gives `M : C.OriginModel Γ.S`.
`ShiftExistenceStatement` gives `h` with `C.Shift v h`, and
`OriginFixerIntegralStatement` gives `hle : C.fixer v ≤ M.integral h`. The
structure `Chart.Coordinates.PointReduction f Γ` is then built from
`M.fixerReduction h hle`:

- `range`: a reduction lies in `Γ.FixedPoints` by
  `OriginInertiaFixedStatement` and `OriginFrobeniusFixedStatement`, which are
  the two conditions in the definition of `Γ.FixedPoints`. Every point of
  `Γ.FixedPoints` is a reduction by `OriginSurjectiveStatement`.
- `kerOpen` is `OriginKernelOpenStatement`.
- `equivariant` is `OriginEquivariantStatement`.
