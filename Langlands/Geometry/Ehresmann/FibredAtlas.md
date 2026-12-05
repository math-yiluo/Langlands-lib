# Fibred atlases and lifts of constant vector fields

This module constructs the vector fields used in the proof of Ehresmann's
fibration theorem (`Langlands.Geometry.Ehresmann.Trivialization`): lifts,
along a map `π : M → E`, of the constant vector fields of the real normed space
`E`, tangent to a given subset `D` of `M`.

## Chart bumps

For a chart `φ : M → H` and a function `g : H → ℝ`, `chartBump φ g` is the
function on `M` equal to `g ∘ φ` on the source of `φ` and to `0` elsewhere. If
`g` is continuous with compact support in the target of `φ` and `M` is
Hausdorff, it is continuous (`continuous_chartBump`), and in another chart `ψ`
it is as smooth as `g` and the transition map `φ ∘ ψ⁻¹`
(`contDiffAt_chartBump_comp`).

`ChartBump A` bundles a chart of the set of charts `A` with a nonnegative `C²`
function with compact support in the chart's target. `bumpSum T` is the sum of
the chart bumps of a finite family `T`. `exists_finset_chartBump`: if `H` is
finite-dimensional and a compact set `K` is covered by the sources of the charts
of `A`, some finite family has positive sum on `K`. The bump functions come from
Mathlib's `exists_contDiff_tsupport_subset`, and the finite family from the
compactness of `K`. This is the partition-of-unity step of the usual
construction, without normalizing the sum.

## Fibred atlases

`IsFibredAtlas π D A` says that the set `A` of charts of `M` with values in
`E × F` is a fibred atlas for `π`, adapted to `D`:

- `fst_eq`: the first coordinate of every chart is `π`, that is, `(φ x).1 = π x`
  on the source of `φ`;
- `contDiffOn`: the transition maps `ψ ∘ φ⁻¹` are `C²` on their domains;
- `adapted`: every chart either misses `D` or meets it exactly in the points of
  its source whose second coordinate vanishes.

So `π` is a `C²` submersion in these charts, and `D` is a submanifold whose
charts are the restrictions of those of `M`, on which `π` restricts to a local
diffeomorphism: this is the local form of a submersion together with a closed
submanifold étale over the base. Consequences:

- `fst_fderiv_transition`: transition maps preserve the first coordinate, so
  their derivatives do too;
- `snd_fderiv_transition`: at a point of `D`, the derivative of a transition map
  sends horizontal vectors `(v, 0)` to horizontal vectors (the line through the
  point in the direction `(v, 0)` stays in the chart image of `D`);
- `fderiv_transition_comp`: the chain rule for transition maps.

## The lifted vector field

`liftField T φ (z, v)` is the lift of the constant vector field `v` of `E`,
written in the chart `φ` at the point `z`: the average, weighted by the chart
bumps of `T` at `x = φ⁻¹ z`, of the vectors
`d(φ ∘ b.chart⁻¹)(b.chart x) (v, 0)`, the horizontal vector `(v, 0)` in the
chart of the bump `b` carried to the chart `φ`. Where the bump sum is positive:

- `liftField_fst`: its first coordinate is `v`, so it lifts `v` along `π`;
- `liftField_snd_of_mem`: at points of `D` its second coordinate vanishes, so it
  is tangent to `D`;
- `liftField_neg`: it is odd in `v`;
- `liftField_compat`: its expressions in two charts are related by the
  derivative of the transition map (chain rule);
- `contDiffAt_liftField`: it is `C¹` jointly in the point and the parameter
  (the bumps are `C²` and the transition maps `C²`, so their derivatives are
  `C¹`).

`liftVectorField T` assembles these into a `ChartVectorField M (E × F) E` with
atlas `A`, defined on the open set where the bump sum is positive, with
parameter `v ∈ E`.

This is the construction in the proof of Lemma 17.2 of P. W. Michor, *Topics in
Differential Geometry* (Graduate Studies in Mathematics 93, AMS, 2008), where a
partition of unity is used to lift the coordinate vector fields `ξ_x` along the
submersion to vector fields `η_x` depending smoothly on the parameter `x`. Here
the lift is in addition tangent to `D`, which gives the relative version of the
theorem.
