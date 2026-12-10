# Closed cubes in `σ → ℂ` and their box thickenings

Module `Langlands.Analysis.SeveralComplex.CartanCube.Cube`, namespace
`Langlands.Analysis.SeveralComplex.CartanCube`.

A *cube* `Q : Cube σ` is given by corners `Q.lo, Q.hi : σ → ℂ` with `(Q.lo k).re ≤ (Q.hi k).re`
and `(Q.lo k).im ≤ (Q.hi k).im` for every `k`; its point set `Q.toSet` is the product over
`k : σ` of the closed axis-parallel rectangles with lower left corner `Q.lo k` and upper right
corner `Q.hi k`. Rectangles may be degenerate (segments or points). These are the compact sets
on which Cartan's Theorems A and B are proved by induction on the number of non-degenerate real
directions, in the manner of Cartan's proof for closed cubes by induction on the real dimension
(H. Cartan, Séminaire Cartan 1951/52, exposé XIX, §2, pp. 19-5–19-8). Gunning–Rossi, *Analytic
functions of several complex variables*, §VI.E–F, follow a related route via matrix splitting
and amalgamation of syzygies.

## Results

- Thickenings (for any coordinate type `σ`): `Q.thick δ` (product of the open rectangles
  enlarged by `δ` on every side),
  `Q.cthick δ` (the closed analogue), `Q.thickFactor δ k` (the `k`-th open factor, with
  `thick_eq_pi : Q.thick δ = univ.pi (Q.thickFactor δ)`), and `Q.enlarge δ hδ`, the cube with
  every side moved outwards by `δ ≥ 0` (`toSet_enlarge`, `thick_enlarge`, `cthick_enlarge`).
- Topology. For a finite coordinate type `σ`: `isOpen_thick`, `isBounded_cthick`,
  `isCompact_cthick` and `isCompact_toSet`. For any `σ`: `isClosed_cthick`,
  `toSet_eq_cthick_zero`, the inclusions `toSet_subset_thick` (for `δ > 0`),
  `thick_subset_cthick`, `cthick_subset_thick` (for `δ < δ'`), monotonicity `thick_mono`,
  `cthick_mono`, and `toSet_nonempty`. (For infinite `σ`, a nonempty `Q.thick δ` has empty
  interior in the product topology, since every basic open set leaves some coordinate
  unconstrained; so for `δ > 0` these sets are not neighbourhoods of the cube. For example, with
  `σ = ℕ` and both corners zero, every basic neighbourhood of `0` contains a point with some
  coordinate equal to `2`, outside `Q.thick 1`.)
- `exists_thick_subset` (for finite `σ`): if `U` is open and `Q.toSet ⊆ U`, then
  `Q.thick δ ⊆ U` for some `δ > 0`. Together with `isOpen_thick` and `toSet_subset_thick`, this
  says that the sets `Q.thick δ` with `δ > 0` form a **neighbourhood basis** of `Q.toSet`.
- Real cuts. For `(Q.lo j).re ≤ t ≤ (Q.hi j).re`, `Q.cutLeft j t` and `Q.cutRight j t` are the
  parts of `Q` with `re z_j ≤ t` and `re z_j ≥ t`, and `Q.slice j t` the part with `re z_j = t`.
  Membership is characterised coordinatewise (`mem_toSet_cutLeft`, `mem_toSet_cutRight`,
  `mem_toSet_slice`, `mem_thick_cutLeft`, `mem_thick_cutRight`, `mem_thick_slice`), the pieces
  lie in `Q` (`toSet_cutLeft_subset`, `toSet_cutRight_subset`, `thick_cutLeft_subset`,
  `thick_cutRight_subset`, `thick_slice_subset`), and the two halves meet exactly in the slice,
  both for the cubes (`toSet_cutLeft_inter_toSet_cutRight`) and for their box thickenings
  (`thick_cutLeft_inter_thick_cutRight`).
- Imaginary cuts. For `(Q.lo j).im ≤ t ≤ (Q.hi j).im`, `Q.cutLow j t` and `Q.cutHigh j t` are
  the parts with `im z_j ≤ t` and `im z_j ≥ t` (`mem_toSet_cutLow`, `mem_toSet_cutHigh`).
- `Q.rot j`: the cube whose `j`-th rectangle is the image of that of `Q` under multiplication by
  `-i`, characterised by `mem_toSet_rot : z ∈ (Q.rot j).toSet ↔ Function.update z j (i * z j) ∈
  Q.toSet`. It turns imaginary cuts into real cuts.

## Proofs

All statements are coordinatewise computations with `Function.update` and the real and
imaginary parts. `exists_thick_subset`: Mathlib's `IsCompact.exists_thickening_subset_open`
gives `δ > 0` with the metric `δ`-thickening of `Q.toSet` inside `U`; a point `z` of
`Q.thick (δ / 2)` is within distance `δ` of the point of `Q.toSet` obtained by clamping the real
and imaginary parts of each coordinate of `z` into the corresponding intervals, because each
coordinate of the difference has real and imaginary parts of absolute value `< δ / 2`.
`isCompact_cthick` follows from closedness and
boundedness in the finite-dimensional space `σ → ℂ`.
