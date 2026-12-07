# Locality of archimedean derivatives on finite central coverings

Module `Langlands.Covering.CentralCoverSliceLocality` proves that derivatives
of functions on a covering `π : E → G(𝔸)` computed on archimedean slices do
not depend on the slice. Functions on `E` are differentiated through
archimedean slices (`IsArchimedeanSlice`, module
`Langlands.Covering.CentralCoverAutomorphicForms`): a slice of `φ` at `e` is a
function `h` on `G(F∞)` with `φ (e y) = h x` for every `y` near `1` in `E` and
every `x` with `π y = x` in `G(𝔸)`. The derivative of `φ` at `e` along an
element `D` of the complex enveloping algebra is `(D h)(1)`, for a plot-smooth
slice `h`. This module shows that the value is the same for every plot-smooth
slice when `π` is a covering map.

## Results

In the namespace `Langlands.Automorphic.GroupSchemeFunctions`, for plot-smooth
functions on `G(F∞)` (`InfinitePlotSmoothFunctions F G`):

- `plotSmoothDifferential_apply_eq_of_eventuallyEq`: if `f = f'` near `g`,
  the derivatives of `f` and `f'` at `g` along a direction `X` of the Lie
  algebra are equal. The derivative is `mvfderiv` of `h ↦ f (g h)` at `1`,
  and `h ↦ f (g h)` and `h ↦ f' (g h)` agree near `1` because left
  multiplication by `g` is continuous. `Filter.EventuallyEq.mfderiv_eq`
  finishes the proof.
- `plotSmoothDifferential_eventuallyEq`: under the same hypothesis the
  derivatives along `X` agree near `g`. The hypothesis holds at every point
  near `g` (`Filter.EventuallyEq.eventuallyEq_nhds`).
- `plotSmoothEnvelopingAction_eventuallyEq` (germ locality of the enveloping
  action): if `f = f'` near `g`, then `D f = D f'` near `g` for every `D` in
  the complex enveloping algebra `AdelicEnvelopingAlgebra F G hsmooth`. The
  proof writes `D` as the image of a tensor and inducts on the tensor algebra,
  as in `plotSmoothEnvelopingAction_leftTranslation` (module
  `Langlands.Automorphic.GroupSchemeAutomorphicLeftTranslation`). Scalars act
  by multiplication. A generator `z ⊗ X` acts by `z` times the derivative
  along `X` (previous result). Sums are handled termwise. A product `y z`
  acts by applying `z`, then `y`: apply the statement for `z`, then the one
  for `y`.

In the namespace `Langlands.Covering.CentralCover`:

- `IsArchimedeanSlice.eventuallyEq`: if `π` is a covering map, two slices `h`,
  `h'` of one function `φ` at one point `e` agree near `1` in `G(F∞)`. Let `V`
  be a neighbourhood of `1` in `E` on which both slice conditions hold. A
  covering map is open (`IsCoveringMap.isOpenMap`), so `π(V)` is a
  neighbourhood of `π 1 = 1`. Its preimage under the continuous inclusion
  `ofInfinite : G(F∞) → G(𝔸)` is a neighbourhood of `1`. For `x` in it pick
  `y ∈ V` with `π y = ofInfinite x`. Then `h x = φ (e y) = h' x`.
- `plotSmoothEnvelopingAction_slice_eq`: if `π` is a covering map and `h`,
  `h'` are plot-smooth slices of `φ` at `e`, then `(D h)(1) = (D h')(1)` for
  every `D`. This follows from the two results above.

## Use

The topology of `UniformGrowthFrechetSpace` on a covering is defined by
weighted derivatives computed on chosen slices (`sliceFamily`,
`weightedDerivative`). `plotSmoothEnvelopingAction_slice_eq` shows that they
do not depend on the choice, so they are linear (module
`Langlands.Covering.CentralCoverUniformGrowthFrechetInstances`). It also shows
that the zero function satisfies the `𝔷`-finiteness condition on every slice
(module `Langlands.Covering.CentralCoverEisensteinContinuationReduction`).

## Provenance

Derived. Germ locality expresses that the enveloping algebra acts by
differential operators, which are local. The slice definitions it applies to
are those of `Langlands.Covering.CentralCoverAutomorphicForms`, which
formalize smoothness of functions on a covering after Mœglin–Waldspurger
(*Spectral Decomposition and Eisenstein Series*, Cambridge University Press,
1995, registered as `moeglin-waldspurger-1995-spectral-decomposition`, I.2.5,
printed p.26). The proofs here are elementary and follow no particular
source.
