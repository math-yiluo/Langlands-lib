# Appell–Humbert coordinates of line bundles on complex abelian schemes

Module `Langlands.AbelianScheme.ComplexAppellHumbertProof`.

The theorem `Langlands.AbelianScheme.complexAppellHumbertExistence` proves
`ComplexAppellHumbertExistenceStatement` (module
`Langlands.AbelianScheme.ComplexAppellHumbertStatement`): for every abelian scheme `A`
over `Spec ℂ`, every complex exponential `u : ComplexExponential A` with period lattice
`Λ = u.periodLattice` and every line bundle `L` on `A`, there are an integral alternating
`i`-invariant form `F : ComplexIntegralAlternatingForm Λ`, a function `α : Λ → ℂ` and
exponential coordinates `c : ExponentialCoordinate u L` with `c.IsAppellHumbert F α`.

This is the existence half of the Theorem of Appell–Humbert (D. Mumford, *Abelian
Varieties*, §2, printed pp. 20–21), transported to `ℂ^d / Λ` along the exponential. The
analytic content is `PeriodicCocycle.exists_appellHumbert` of
`Langlands.Analysis.SeveralComplex.PeriodicCocycleFactor`; this module translates between
the algebraic line bundle `L` and the holomorphic cocycle on `ℂ^d` that the analytic
theorem takes as input. The analytic theorem does not follow Mumford's proof: it proceeds
through a periodic hermitian metric, its Levi form and the `∂∂̄`-lemma on the torus (see
the Markdown page of that module).

## Values along the exponential (namespace `AppellHumbert`)

- `val u U a z = complexLocalValue A (u.exp z) U a` is the value at `exp z` of a regular
  function `a` on a Zariski open `U`. It is additive and multiplicative (`val_add`,
  `val_mul`), compatible with restriction when `expPoint z ∈ V ≤ U` (`val_res`), equal to
  `1` on `1` (`val_one`) and nonzero on units (`val_ne_zero_of_isUnit`), all at points with
  `expPoint z ∈ U`.
- Periodicity: for `l ∈ Λ`, `u.exp (z + l) = u.exp z` (`exp_add_of_mem`), so
  `val_add_of_mem` and `expPoint_add_of_mem` hold.
- `isOpen_setOf_expPoint_mem`: `{z | expPoint z ∈ U}` is open in `ℂ^d`, since the
  Zariski open `U` is open in the complex point topology
  (`Langlands.AlgebraicGeometry.PointManifold.isOpen_setOf_mem`) and the exponential is
  continuous for it.
- `analyticAt_val`: `val u U a` is complex analytic at every `z` with `expPoint z ∈ U`
  (the field `ComplexExponential.analyticAt`).

## The period lattice

`Λ` is a `ℤ`-lattice in `ℂ^d`, hence free of finite rank. `periodBasis u` is a `ℤ`-basis
of `Λ` (`Module.finBasis`), and `realBasis u` is the same family as a real basis of `ℂ^d`
(`Module.Basis.ofZLatticeBasis`). With it, the points `latticePoint (realBasis u) m` of
`Langlands.Analysis.PeriodicFourier` are exactly the periods: `latticePoint_eq`,
`latticePoint_mem`, and `latticePoint_repr` (a period is the lattice point of its
coordinates in `periodBasis u`).

## Frames and the holomorphic cocycle

- `FrameIndex L` is the type of local frames of `L`: pairs of a Zariski open `T` and a
  section `e` of `L` over `T` that is a frame on `T` (`Scheme.Modules.IsFrameOn`). Every
  point of `A` lies in the open set of some frame (`exists_frameIndex`, from
  `OpenImmersionIdeal.exists_isFrameOn_of_isLocallyFreeRankOne`).
- `transition i j` is the unit on `T i ⊓ T j` with `e j = transition i j • e i`
  (`CocycleGluing.frameCocycle`); it satisfies the cocycle law (`isCocycle_transition`).
- `periodicCocycle u L : PeriodicCocycle (realBasis u) (FrameIndex L)` has the open sets
  `W i = {z | expPoint z ∈ T i}` and the transition functions
  `G i j = val u (T i ⊓ T j) (transition i j)`. The sets `W i` are open, `Λ`-periodic and
  cover `ℂ^d`; each `G i j` is periodic, holomorphic and nonvanishing on `W i ∩ W j`, and
  `G i j * G j k = G i k` on triple intersections (values of the cocycle law of
  `transition`).

## Coordinates of sections

- `coeff L i s`, for a section `s` of `L` over `U`, is the coefficient of `s` with
  respect to the frame `e i` on `U ⊓ T i` (`CocycleGluing.frameCoeff`). It is additive,
  multiplies by restricted regular functions, commutes with restriction, and
  `coeff L i (e i) = 1` (`coeff_add`, `coeff_smul`, `coeff_res`, `coeff_frame`).
- `val_coeff_eq`: at a point `z` with `expPoint z ∈ U ⊓ T i ⊓ T j`,
  `val (coeff L i s) z = G i j z * val (coeff L j s) z`. Proof: on `U ⊓ T i ⊓ T j`,
  `s = coeff j s • e j = (coeff j s * transition i j) • e i`, so by uniqueness of
  coefficients (`CocycleGluing.frameCoeff_eq`) the restriction of `coeff i s` is
  `transition i j * coeff j s`; take values.
- `idx u L z` is a chosen frame whose open set contains `expPoint z` (`mem_idx`).
- `coordOf u L c U s z = val (coeff L (idx z) s) z * c (idx z) z` for functions
  `c : FrameIndex L → ℂ^d → ℂ`. If `c j = G i j * c i` on `W i ∩ W j`, the coordinate can
  be computed with any frame `i` whose open set contains `expPoint z` (`coordOf_eq`): the
  two factors `G` cancel by `val_coeff_eq`.
- `exponentialCoordinate u c hcd hc0 hc : ExponentialCoordinate u L` packages `coordOf`
  when each `c i` is complex differentiable and nonvanishing on `W i` and
  `c j = G i j * c i`. Additivity, the smul and restriction laws follow from those of
  `coeff` and `val`. Analyticity at `z`: near `z` the coordinate equals
  `val (coeff L i s) * c i` for the fixed frame `i = idx z` (`coordOf_eq` on the open set
  `{w | expPoint w ∈ U ⊓ T i}`); the first factor is analytic by `analyticAt_val`, the
  second by `analyticAt_of_differentiableOn` of
  `Langlands.Analysis.SeveralComplex.DifferentiableAnalytic` (complex differentiable on an
  open subset of `ℂ^d` implies analytic). Nondegeneracy: the frame `e (idx z)` has
  coordinate `c (idx z) z ≠ 0`.

## Integral forms

For a real bilinear form `B` on `V` and a `ℤ`-submodule `Λ` such that `B v w` is an integer
for `v, w ∈ Λ`, `integralFormOf B Λ h` is the `ℤ`-bilinear form `(v, w) ↦ round (B v w)`
on `Λ`, and `integralFormOf_apply` says that its values cast to `ℝ` are the values of `B`
(`round_cast_of_integral`).

## Proof of the theorem

Apply `PeriodicCocycle.exists_appellHumbert` to `periodicCocycle u L`. It gives functions
`c i`, complex differentiable and nonvanishing on `W i` with `c j = G i j * c i`, and a
real bilinear form `E` on `ℂ^d` that is alternating, `i`-invariant and integer-valued on
pairs of lattice points, such that for each `m` there is `a m` with `‖a m‖ = 1` and
`c i (z + l) = a m · exp (π H(z, l) + (π / 2) H(l, l)) · c i z` on every `W i`, where
`l = latticePoint (realBasis u) m` and `H(x, y) = E(i x, y) + i E(x, y)`.

- `F` has real form `B = E` (as a bilinear map), integral form `integralFormOf B Λ`
  (integrality on `Λ × Λ` follows from `latticePoint_repr`), and the alternating and
  `i`-invariance fields of `E`.
- `α l = a m` for the coordinates `m` of `l` in `periodBasis u`, so `‖α l‖ = 1`.
- The coordinates are `exponentialCoordinate u c …`.
- Transformation law: given `U`, `s`, `l ∈ Λ` and `z` with `expPoint z ∈ U`, let
  `i = idx u L z`. Since `expPoint (z + l) = expPoint z`, `coordOf_eq` computes both
  `coord U s (z + l)` and `coord U s z` with the same frame `i`, and
  `val (coeff L i s) (z + l) = val (coeff L i s) z`. The law for `c i` at `z` then gives
  `coord U s (z + l) = appellHumbertFactor E α l z · coord U s z`, because
  `appellHumbertHermitian` and `hermitianOfImag` are the same expression
  `E(i x, y) + i E(x, y)`.

## Sources

D. Mumford, *Abelian Varieties* (Tata Institute of Fundamental Research Studies in
Mathematics 5, Oxford University Press, 1970), §2, printed pp. 19–21: the factor
`α(u) e^{π H(z, u) + (π/2) H(u, u)}`, the line bundles `L(H, α)` and the Theorem of
Appell–Humbert. This module proves the existence part of that theorem for the analytic
line bundles attached to algebraic line bundles on complex abelian schemes, by a different
proof (see above).
