# The special torus of a chart through the chart torus

The module `Langlands.Endoscopy.Weighted.FacetSplitTorusFactor` relates the maximal split torus
`a : T ⟶ C.G` over `F` that the predicate `Chart.Special` (in
`Langlands.Endoscopy.Weighted.FacetBase`) provides for a tame chart `C : Chart R P` to the
pinned torus of the chart. Over the separable closure `K` of `F`, the torus `T` factors through
the chart torus; the characters of the chart torus, indexed by the character lattice `D.X` of
the based datum, then restrict to characters of `T`. In these terms every cocharacter of `T`
lies in the apartment of the chart, and the relative roots of `a` are the nonzero restrictions
of the roots of the subsystem `R`. This is the familiar description of a maximal split torus
`S` inside a maximal torus `T'`: the relative roots `Φ(S, G)` are the nonzero restrictions of
the absolute roots `Φ(T', G)` (Borel–Tits, *Groupes réductifs*, Publ. Math. IHÉS 27 (1965),
§§4–5; Borel, *Linear algebraic groups*, 2nd ed., §21), written in the coordinates of a chart.
The two last results are the `apartment` and `roots` conditions of the structure
`Facet.Inherited.SplitApartment` of `Langlands.Endoscopy.Weighted.FacetSplitApartment`, for
`incl = a` and `restrict = Chart.restrict`.

Throughout, `BC` is base change of group schemes along `F → K`, `C.point b` is the image in
the geometric points of `C.G` of a geometric point `b` of the pinned torus (conjugated by the
chart point `C.g`), and `C.InApartment ψ w` says that on every geometric point a cocharacter
`ψ` is conjugate by the chart point to a point of the pinned torus on which each character `χ`
takes the value `u ^ w χ`.

## Factorization detected on rational points

Let `K` be a separably closed field.

- `GroupScheme.commute_of_rationalPoints`: for homomorphisms `b : B ⟶ H` and `j : P ⟶ H` from
  smooth group schemes over `K` into a separated one, if the images of rational points commute,
  then the images of all points commute. The two products `b(x) j(y)` and `j(y) b(x)`, viewed as
  morphisms `B × P → H`, agree on rational points; `B × P` is smooth, hence reduced
  (`SmoothReducedBase.isReduced_of_smooth_over_spec`), and its rational points are dense
  (`hasDenseRationalPoints_of_smooth_of_isSepClosed`), so the two morphisms are equal
  (`hom_ext_of_denseRationalPoints`).
- `GroupScheme.IsMaximalSplitTorus.exists_factor_of_rationalPoints`: if `j : T ⟶ M` is a maximal
  split torus of an affine group over `K` and `b : B ⟶ M` is a homomorphism from a smooth split
  torus whose rational points land in the image of `j`, then `b` factors through `j`. The image
  of `b` then commutes with `j` on rational points, since `T` is commutative, hence on all
  points by the previous lemma, and the Library theorem
  `IsMaximalSplitTorus.exists_factor_of_commute` gives the factorization.

## The chart torus

- `Chart.torusIncl`: the inclusion of the pinned torus `C.p.toSplitPinning.torus` into
  `BC C.G`, followed by inner conjugation by the chart point.
- `Chart.point_eq`: `C.point h` is the geometric point of `C.G` corresponding to
  `h ≫ torusIncl`; this unfolds the conjugation by the constant point of the chart.
- `Chart.isMaximalSplitTorus_torusIncl`: `torusIncl` is a maximal split torus, since the pinned
  torus is a split maximal torus and conjugation is an isomorphism.
- `Chart.mem_roots_torusIncl`: a character of the pinned torus is a root of `torusIncl` exactly
  when it is `C.L.weight (D.datum.root x)` for some `x ∈ R`. The roots are invariant under the
  inner isomorphism (`roots_mem_of_transport_iff`), the roots of the pinning are the roots of
  its root datum, and the chart indexing `C.L.index` identifies them with the roots of `R`.
- `Chart.exists_torusFactor`: a split torus `a : T ⟶ C.G` over `F` whose geometric points all
  lie in the embedded chart torus (`∀ s, ∃ b, s ≫ a = C.point b`) factors after base change
  through `torusIncl`: there is `f : BC T ⟶ C.p.toSplitPinning.torus` with
  `f ≫ torusIncl = BC a`. Rational points over `K` of `BC T` are geometric points of `T`, so
  the hypothesis and `point_eq` say that `BC a` maps rational points into the chart torus, and
  `exists_factor_of_rationalPoints` applies.

## The special torus

In the section `SpecialTorus`, `a : T ⟶ C.G` is a maximal split torus over `F` whose geometric
points lie in the embedded chart torus; these are the first two clauses of `Chart.Special`.

- `Chart.torusFactorHom` and `Chart.torusFactor`: the factorization of `exists_torusFactor`, as
  a homomorphism of group schemes and of commutative group schemes;
  `Chart.torusFactorHom_comp` records `torusFactorHom ≫ torusIncl = BC a`.
- `Chart.point_torusFactor`: a geometric point `s` of `T` satisfies
  `s ≫ a = C.point (s' ≫ torusFactorHom)`, where `s'` is `s` read as a rational point of
  `BC T`.
- `Chart.restrict : D.X →ₗ[ℤ] characterLattice T`: the chart character `C.L.weight χ` pulled
  back along `torusFactor`, then descended to `T` by the isomorphism
  `characterLattice.baseChangeEquiv` between the characters of the split torus `T` and those of
  its base change. `Chart.baseChange_restrict` states that the base change of `restrict χ` is
  `torusFactor ≫ C.L.weight χ`, and `Chart.characterValue_restrict` that on a geometric point
  `s` of `T` the value of `restrict χ` is the value of `C.L.weight χ` at `s' ≫ torusFactorHom`
  (from `Lie.characterValue_baseChange` and `Lie.characterValue_comp`).
- `Chart.inApartment_restrict`: for every cocharacter `ν` of `T`, the cocharacter `ν ≫ a` of
  `C.G` lies in the apartment of `C` with pairing `χ ↦ ⟨restrict χ, ν⟩`. On a geometric point
  `u`, the point of the pinned torus is the factor of `u ≫ ν` given by `point_torusFactor`; the
  value of `χ` there is the value of `restrict χ` at `u ≫ ν`, which is `u ^ ⟨restrict χ, ν⟩` by
  `latticePairing_apply` and the value of a power map on `Gm`.
- `Chart.mem_relativeRoots_iff`: a character `ψ` of `T` is a relative root of `a` exactly when
  `ψ ≠ 0` and `ψ = restrict (D.datum.root x)` for some `x ∈ R`. Relative roots are roots
  (`relativeRoots_eq_roots`), which are computed after base change
  (`mem_roots_baseChange_iff`); since `BC a = torusFactor ≫ torusIncl` with both tori split, the
  roots of `BC a` are the nonzero pullbacks along `torusFactor` of the roots of `torusIncl`
  (`mem_roots_comp_iff`), and `mem_roots_torusIncl` and `baseChange_restrict` translate this
  into restrictions of the roots of `R`, the base change of characters being injective.
