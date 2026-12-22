# Reduction of the orbit depth bound to charts built from words

The module `Langlands.Endoscopy.Weighted.FacetOrbitDepthAmbient` reduces the orbit depth
bound `Langlands.Endoscopy.Weighted.Facet.OrbitDepthStatement` (module
`Langlands.Endoscopy.Weighted.FacetOrbitDepth`) to charts whose root vectors are produced
from the pinning by words.

## The statement for charts built from words

`WordOrbitDepthStatement` is `OrbitDepthStatement` with one hypothesis changed. In
`OrbitDepthStatement` the chart `C : Chart R P` is assumed `C.NormalizedBy w`: there are an
ambient chart `M : Chart W P` with `M.FromWords w`, an inclusion `R ⊆ W` and a homomorphism
`j : C.G ⟶ M.G` with `M.Restricts C h j` (module `Langlands.Endoscopy.Weighted.FacetNormalization`).
In `WordOrbitDepthStatement` the chart is `M : Chart W P` itself, assumed `M.FromWords w`
(module `Langlands.Endoscopy.Weighted.FacetChart`: the root vectors of `M` are the
conjugates of the pinned simple root vectors by products of the simple lifts of a family of
Kostant root maps along the words). All other hypotheses and the conclusion are those of
`OrbitDepthStatement`: for a toral vector `X` over the separable closure `K` of `F` and a
geometric point `g`, if `Ad(g) (M.expand (X, 0))` satisfies the split depth bound
`M.splitBound v d`, then every character value `X χ` has valuation at least `d`
(valuation `LocalField.algebraicExtensionAddValuation F K`). The hypotheses
`WaldspurgerGood N (ringChar k)` and `Module.finrank ℤ D.X ≤ N` are kept, so that the
statement asks no more than `OrbitDepthStatement` does of an ambient chart.

This is the special case of `OrbitDepthStatement` in which `C = M`, `R = W` and `j` is the
identity (`Chart.Restricts.refl`), and the theorem below shows that it also implies the
general case.

## Results

- `Chart.Restricts.expand_symm_adjoint`: if `C.Restricts E h j`, then for a toral vector
  `X` and a geometric point `g` of `E.G`, the coordinates of
  `Ad(g ≫ j) (C.expand (X, 0))` in the chart `C` are those of `Ad(g) (E.expand (X, 0))` in
  the chart `E`, with the root coordinates extended by zero to the larger root set
  (`insertRoots`).
- `Chart.Restricts.splitBound_adjoint`: under the same hypothesis, `E.splitBound v d` for
  `Ad(g) (E.expand (X, 0))` implies `C.splitBound v d` for `Ad(g ≫ j) (C.expand (X, 0))`.
- `orbitDepth_of_words`: `WordOrbitDepthStatement` implies `OrbitDepthStatement`.

## Proofs

`Chart.Restricts.expand_symm_adjoint`. The tangent map `Lie.targetMapLinear j K` of `j`
commutes with the adjoint actions (`SplitExistence.targetMapLinear_adjoint`): it carries
`Ad(g) Y` to `Ad(g ≫ j) (dj Y)`. The field `Chart.Restricts.expand` of the restriction says
`dj (E.expand (X, z)) = C.expand (X, insertRoots h z)`. With `z = 0` this gives
`dj (E.expand (X, 0)) = C.expand (X, 0)`, since `insertRoots h 0 = 0`. Writing
`Y = Ad(g) (E.expand (X, 0))` as `E.expand (E.expand.symm Y)` gives
`dj Y = C.expand ((E.expand.symm Y).1, insertRoots h (E.expand.symm Y).2)`. Hence
`Ad(g ≫ j) (C.expand (X, 0)) = dj Y` has the stated coordinates.

`Chart.Restricts.splitBound_adjoint`. By the previous result the toral coordinates
agree, which gives the torus half of `C.splitBound`. For a root `a` of the larger set: if
`a` lies in the smaller set, its coordinate is the coordinate of `a` in the chart `E`, and the
bounds agree because `rootDepth v d a = d - v (root a)` depends only on the underlying index
of `a`; otherwise the coordinate is `0`, of valuation `⊤`.

`orbitDepth_of_words`. Given the data of `OrbitDepthStatement`, unpack `C.NormalizedBy w`
into `M`, `h`, `j`, `M.FromWords w` and `M.Restricts C h j`. By
`Chart.Restricts.splitBound_adjoint` the point `g ≫ j.hom.hom` of `M.G` satisfies the
hypothesis of `WordOrbitDepthStatement` for the same `v`, `d` and `X`, which gives the
bound on every `X χ`.
