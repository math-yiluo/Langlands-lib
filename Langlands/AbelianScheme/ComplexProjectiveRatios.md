# Projective ratio coordinates on the complex points of an abelian scheme

Module `Langlands.AbelianScheme.ComplexProjectiveRatios`, namespace
`Langlands.AbelianScheme.ComplexProjectiveRatios`. It imports
`Langlands.AbelianScheme.ComplexExponentialStatement`,
`Langlands.Analysis.SeveralComplex.ProjectiveRatioDimension` (the structure
`ProjectiveRatioSystem` and its submodules `vanishing`),
`Langlands.AlgebraicGeometry.ProjectiveSpace.ChartPointCoordinates`,
`Langlands.AlgebraicGeometry.ProjectiveSpace.TwistOne`,
`Langlands.AlgebraicGeometry.PointManifold.SmoothSchemeLocalValues` and
`Langlands.AlgebraicGeometry.PointTopology.SchemeLocalSections`.

The complex points `ComplexPoints X` of an abelian scheme `X` over `Spec ℂ` carry the
topology `complexPointTopology X` (module `ComplexExponentialStatement`), which is used
as a local instance. A morphism `e : X.X.left ⟶ ProjectiveSpace ℂ N` with
`he : e ≫ projectiveSpaceToSpec ℂ N = X.X.hom` sends every complex point to a rational
point of `ℙᴺ`, hence gives it normalized homogeneous coordinates. The module packages
these coordinates as a `ProjectiveRatioSystem` on `ComplexPoints X` and relates it to
the scheme `X`: the charts are open, the ratios are local values of regular functions,
and homogeneous vanishing is a Zariski closed condition.

## Definitions

- `pointImage e p`: the rational point `p.toMul.left ≫ e` of `ℙᴺ` attached to a complex
  point `p`; `pointImage_comp_toSpec` shows it is a section of `ℙᴺ → Spec ℂ`.
- `coords e he p : Fin (N + 1) → ℂ`: the normalized coordinates
  `pointCoordinates N (pointImage e p) _` of that point.
- `ratioSystem e he : ProjectiveRatioSystem (ComplexPoints X) N`: `chart j` is the set of
  points with `coords e he p j ≠ 0`, and `ratio j i p = coords e he p i / coords e he p j`.
  The axioms of `ProjectiveRatioSystem` hold by field arithmetic; every point lies in the
  chart of its index `pointChartIndex`, where its normalized coordinate is `1`.
- `ratioSection e j i`: the pullback along `e` of the regular function `Xᵢ / Xⱼ` on the
  chart `D₊(Xⱼ)` (`projectiveSpaceCoordinateRatio`), a section of `X` over
  `e ⁻¹ᵁ D₊(Xⱼ)`.

## Results

- `isOpen_pointLocus`: for an open `U` of the underlying scheme of `X`, the complex points
  located in `U` form an open set. `isClosed_pointLocus` is the same for closed sets.
- `mem_chart_iff`: `p ∈ chart j` iff the point of `X` underlying `p` lies in
  `e ⁻¹ᵁ D₊(Xⱼ)`; hence `isOpen_chart`: every chart is open.
- `ratio_eq_complexLocalValue`: on `chart j`, `ratio j i p` equals
  `complexLocalValue X p (e ⁻¹ᵁ D₊(Xⱼ)) (ratioSection e j i)`, the value at `p` of the
  pulled-back ratio section.
- `eval_ratio_eq_zero_iff`: for `p ∈ chart j` and `P` homogeneous of degree `k`,
  `eval (fun i => ratio j i p) P = 0` iff `P` lies in the homogeneous prime of the image
  point `e (p)`.
- `mem_vanishing_singleton_iff`: for homogeneous `P`, `P ∈ vanishing {p}` iff the point of
  `X` underlying `p` is not in `e ⁻¹ᵁ D₊(P)`.
- `mem_vanishing_of_mem_closure`: if a homogeneous `P` vanishes on a set `S` of complex
  points, then it vanishes at every complex point whose underlying point of `X` lies in the
  Zariski closure of the points underlying `S`.

## Proofs

`isOpen_pointLocus` reduces, through the definition of `complexPointTopology` as the
topology induced from `schemePointTopology`, to `isOpen_schemePointLocus`; a morphism
`Spec ℂ ⟶ X` has a single point in its image because `Spec ℂ` has one point.

`mem_chart_iff` is `mem_coordinateOpen_iff` (module `ChartPointCoordinates`) applied to the
rational point `pointImage e p`.

For `ratio_eq_complexLocalValue`, the local value is the evaluation at `p` of the germ of
`ratioSection e j i` (`PointManifold.pointEval_germ_eq_appLE`). By functoriality of
`appLE` this is the pullback of `Xᵢ / Xⱼ` along `pointImage e p`. The point
`pointImage e p` equals the chart point of the coordinate evaluation
`coordinateChartMap N (coords e he p) j _` (`chartPoint_coordinateChartMap`), so
`chartPoint_appLE_awayToSection` evaluates the pullback as
`coords i / coords j` (`coordinateChartMap_ratio`).

`eval_ratio_eq_zero_iff`: the ratio vector is `(coords j)⁻¹ • coords`; homogeneity
(`eval_smul_of_isHomogeneous`) removes the nonzero factor, and
`hasCoordinates_pointCoordinates` converts vanishing at `coords` into membership in the
homogeneous prime. `mem_vanishing_singleton_iff` combines this with
`mem_asHomogeneousIdeal_iff_not_mem_basicOpen`. Finally
`mem_vanishing_of_mem_closure` holds because the points of `X` at which `P` vanishes form
the complement of the open set `e ⁻¹ᵁ D₊(P)`, which is closed and contains the points
underlying `S`.

## Provenance (derived)

The ratio system is the classical description of a map to `ℙᴺ` by homogeneous coordinates
`x₀ : … : x_N`, with charts `xⱼ ≠ 0` and affine coordinates `xᵢ / xⱼ`. The module supplies
the interface between the scheme-theoretic projective embedding of an abelian scheme and
the analytic counting of forms in `ProjectiveRatioDimension`, as used in the proof of
`complexHomAlgebraicity` (module `ComplexHomAlgebraicityProof`). The statements and their
formulation are internal to the Library.
