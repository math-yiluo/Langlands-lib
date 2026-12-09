# Integrals of periodic functions over a box of adelic fundamental domains

Module `Langlands.Covering.AdeleBoxIntegrals`, namespace `Langlands.Covering.GenuineAutomorphic`.

## Setting

`K` is a number field with compact adele quotient `𝔸_K / K`. `adeleCovolumeHaar K` is the Haar
measure of `𝔸_K` for which the quotient has volume one and `adeleCovolumeDomain K` is the
selected measurable fundamental domain `F` of `K` in `𝔸_K` (module
`Langlands.Covering.AdeleCovolumeHaar`). The adeles and their quotient carry their Borel
σ-algebras as local instances.

## Definitions

- `adeleBoxMeasure K`: the restriction of `adeleCovolumeHaar K` to `F`; a probability measure
  (instance `isProbabilityMeasure_adeleBoxMeasure`). For a finite type `ι`, the product measure
  `Measure.pi fun _ : ι => adeleBoxMeasure K` on `𝔸_K^ι` is the *box measure*: it lives on the box
  `F^ι`.
- `rationalVector c`: a vector `c ∈ K^ι` viewed in `𝔸_K^ι` through the diagonal embedding.
- `coordinateQuotient t`: the coordinatewise reduction `𝔸_K^ι → (𝔸_K / K)^ι`, an additive open
  quotient map (`isOpenQuotientMap_coordinateQuotient`, `coordinateQuotient_add`), which kills the
  rational vectors (`coordinateQuotient_rationalVector`).

## Results

General measure theory:

- `integrable_of_continuous_of_compactSpace`, `continuous_integral_of_compactSpace`: on a compact
  space with a finite measure, continuous functions are integrable, and `x ↦ ∫ f(x, y) dν(y)` is
  continuous for jointly continuous `f`. For the second, the open set of pairs `(x, y)` with
  `‖f(x, y) - f(x₀, y)‖ < δ` contains `{x₀} × Y`, so by the tube lemma it contains `V × Y` for a
  neighbourhood `V` of `x₀`; on `V` the two integrals differ by at most `ν(Y) · δ`.
- `eq_of_isProbabilityMeasure_of_isAddLeftInvariant`: on a compact Hausdorff additive topological
  group, a left invariant probability measure equals any Haar probability measure. It is the
  uniqueness of Haar measure on a compact group (`isAddInvariant_eq_smul_of_compactSpace`) with the
  scalar fixed by total mass one.

Box integrals. Unless stated otherwise, `G : 𝔸_K^ι → ℂ` is continuous and periodic:
`G (t + rationalVector c) = G t` for every `c ∈ K^ι`.

- `exists_continuous_descent`: `G` descends to a continuous function on `(𝔸_K / K)^ι`, since
  `coordinateQuotient` is an open quotient map whose fibres are the cosets of `K^ι`.
  `exists_bound_of_periodic`: `G` is bounded, since the quotient is compact.
- `measurePreserving_coordinateQuotient`: reduction carries the box measure to the product of the
  Haar probability measures `adeleQuotientHaar K`, coordinate by coordinate
  (`measurePreserving_adeleQuotientMap`). So the box integral of `G` is the integral of its descent
  over `(𝔸_K / K)^ι`.
- `integral_box_add`: `∫ G (t + w) = ∫ G t` over the box, for every `w ∈ 𝔸_K^ι`. Both sides are
  integrals of descents over `(𝔸_K / K)^ι`, and the Haar measure there is translation invariant.
- `integrable_box_of_continuous`, `integrable_box_prod_of_continuous`: continuous functions (not
  necessarily periodic) are integrable for the box measure, and for the product of two box
  measures, because the box measure is concentrated on the compact set `(closure F)^ι`
  (`isCompact_closure_adeleCovolumeDomain`).
- `integral_box_shear`: let `P` be a decidable predicate on `ι`, let `G` be continuous and
  periodic under the rational vectors supported on `P` (not necessarily under all of `K^ι`), and let `W : 𝔸_K^ι → 𝔸_K^ι` be continuous, supported on the
  coordinates in `P`, and dependent only on the coordinates outside `P`. Then
  `∫ G (t + W t) = ∫ G t` over the box. Proof: split `𝔸_K^ι` as `𝔸_K^P × 𝔸_K^{¬P}`
  (`piEquivPiSubtypeProd`, which carries the box measure to the product of the two box measures);
  by Fubini's theorem integrate first over `𝔸_K^P`, where the shear is a translation by a vector
  depending only on the outer variable, and apply `integral_box_add` to the inner integral.
- `exists_continuous_descent_addMonoidHom`, `integral_box_comp_addEquiv`: a continuous additive
  automorphism `L` of `𝔸_K^ι` with continuous inverse, such that `L` and `L⁻¹` map `K^ι` into
  itself, descends to a continuous additive automorphism `T` of the compact group `(𝔸_K / K)^ι`;
  the image of the Haar probability measure under `T` is a left invariant probability measure,
  hence the Haar probability measure, so `∫ G (L t) = ∫ G t` over the box.

## Use

These lemmas are the analytic input of `Langlands.Covering.GenuineBlockAverageCalculus`, where an
average along a lifted block unipotent radical is written as a box integral
(`blockUnipotentAverage_eq_box`), commuted through another one by a shear, and transported by the
rational automorphisms `X ↦ M X N`.
