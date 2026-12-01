# Haar measure estimates for triangular conjugation charts

## Statement

Let `F` be a nonarchimedean local field, `T` a rational maximal torus of
`GL_n(F)` and `D` the Weyl discriminant. Write `Tri` for the upper
triangular matrices `upperTriangularSubalgebra F F n` and `Mat` for all
`n × n` matrices, with additive Haar measures `μU` on `Tri` and `μM` on
`Mat` (for any Borel measurable structures). Fix compact sets `S` in `T`,
`U` in the invertible upper triangular subgroup and `K` in `GL_n(F)`.
Send a pair `(p, k)` in `U × K` to its raw entries `(p, k)` in
`Tri × Mat`, and restrict the product measure `μU × μM` to the image of
`U × K`. `GeneralLinearTriangularConjugationMeasureStatement` asserts a
constant `C ≥ 0` such that for every `t ∈ S` with `D(t) ≠ 0`, the
pushforward of this restricted measure under `(Y, X) ↦ Y (X⁻¹ t X)` is at
most `C |D(t)|^{-1/2} μM`. On the restricted set the second coordinate is
invertible, so `Ring.inverse` in the statement is the matrix inverse
there. Absolute values are residue-normalized.
`generalLinearTriangularConjugationMeasure` proves the proposition.

This is a quantitative form, in additive coordinates and with the
discriminant dependence explicit, of the pushforward under the
triangular multiplication and conjugation map in Harish-Chandra, *A
submersion principle and its applications* (1981), §4, printed
pp. 98–99, and Theorem 4 of §5, printed pp. 101–102. The discriminant is
the ordinary group discriminant from Clozel, *Invariant harmonic
analysis on the Schwartz space of a reductive p-adic group* (1991),
printed p. 105.

## Proof

The raw coordinates of an invertible triangular factor and a conjugator
vary continuously with those factors. The determinant of the chart
differential is also continuous, by evaluating its matrix-valued formula
on the coordinate basis and taking the determinant. Thus on a compact
source, the closed condition that a chosen Jacobian determinant has a
prescribed absolute lower bound defines a compact set of source points.

The chart is measurable because the inverse in its formula is the adjugate
scaled by the inverse determinant, with scalar inversion also defined at
zero. On the compact image of a set of source pairs satisfying the inverse
Jacobian bound, every strict derivative is a continuous linear equivalence.
The chart fibers on this image inject into the uniformly bounded nonsingular
fibers. The additive Haar domination theorem for strict derivatives and
finite fibers then bounds the pushforward on the compact chart image.

To pass to `Tri × Mat`, the inverse of the chart's input linear
equivalence transports `μU × μM` to an additive Haar measure on the
chart coordinates. The map `(Y, X) ↦ Y (X⁻¹ t X)` is the chart in these
coordinates followed by the output linear equivalence and the projection
to the matrix component. The output linear equivalence identifies the
chart coordinates with `Mat` times the retained coordinates. By
uniqueness of additive Haar measure, the transported Haar measure there
is a constant multiple of `μM` times an additive Haar measure on the
retained coordinates. The retained coordinates of every chart value
from `U × K` are entries of the conjugator, so they lie in the compact
image of `K`. Restricting to that compact set and projecting to `Mat`
costs its finite measure. This gives, for each choice of retained
coordinates, a constant `B` independent of `t` that bounds the
pushforward from any compact subset of `U × K` on which the inverse
Jacobian is at most `c` by `c B μM`.

The modulus in the domination theorem is the residue-normalized absolute
value. By `map_mul_left_addHaar`, `absE_units` and
`haarAbsoluteValueComparison`, it is the factor by which multiplication
by a nonzero scalar scales additive Haar measure on `F`.

Let `C₀` be the constant of `generalLinearTriangularConjugationJacobian`
for `S`, `U` and `K`. For regular `t`, the compact subsets of `U × K` on which
`√|D(t)| ≤ C₀ |det|` for the Jacobian of a given chart cover `U × K`.
On each of them the Jacobian determinant is nonzero and its inverse
absolute value is at most `C₀ / √|D(t)|`. There are finitely many
choices of retained coordinates, so the subadditivity of measure over
this cover gives the statement with `C` equal to `C₀` times the sum of
the constants `B`.
