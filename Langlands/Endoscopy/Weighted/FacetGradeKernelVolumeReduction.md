# Grade-kernel volumes from Lie lattice masses

This module proves `gradeKernelVolume_of_inputs`: `GradeKernelVolumeStatement`
(module `FacetHeightLawInputs`) follows from `LatticeMassProductStatement` and
`GradeKernelLieMassStatement` (module `FacetGradeKernelVolumeInputs`). It
proves nothing about those two statements.

The rational Lie algebra carries the module topology (`lieSpaceTop`) and the
Borel σ-algebra (`lieSpaceMeasurable`), as in `FacetGradeKernelVolumeInputs`.

## Helper lemmas

- `measure_eq_card_mul_of_surjective`: let `L` and `S ≤ L` be additive
  subgroups of an additive group `V` with measurable addition, `S` measurable,
  and let `ρ : L →+ Q` be a surjection onto a finite additive group whose kernel
  is `S`. Then `m L = Nat.card Q * m S` for every left-invariant measure `m`.
  Proof: choose a preimage `s a ∈ L` of each `a : Q`. The translates
  `T a = {Y | -(s a) + Y ∈ S}` are measurable (preimages of `S` under a
  translation) and have mass `m S` (`measure_preimage_add`). They are pairwise
  disjoint, since `Y ∈ T a ∩ T b` puts `s b - s a` in the kernel `S`, so
  `b - a = ρ (s b - s a) = 0`. Their union is `L`: `Y ∈ L` lies in
  `T (ρ Y)` because `ρ (Y - s (ρ Y)) = 0`, and conversely
  `Y = s a + (-(s a) + Y)` is a sum of elements of `L`. Countable additivity
  (`measure_iUnion`) over the finite index `Q` gives the formula.
- `lattice_measure_real`: at a position `z` of a realized chart
  (`hr : C.Realizes t`, `hz : t.Position z`) and for a Haar measure `m` on the
  rational Lie algebra,
  `m.real (f.lattice z 0) = Nat.card (t.grade z 0) * m.real (f.strict z 0)`.
  This is the previous lemma for `L = f.lattice z 0`, `S = f.strict z 0`
  (`Chart.Coordinates.strict_le`) and the reduction
  `f.reduce z 0 t _ : f.lattice z 0 →+ t.grade z 0`, which is surjective
  (`Chart.Coordinates.reduce_surjective`, from `Chart.Realizes.leading_range`)
  with kernel the strict lattice (`Chart.Coordinates.reduce_zero_iff`). The
  grade is finite by `finiteGrade`. The strict lattice is open by
  `latticeTopology`, hence Borel measurable. Addition is continuous for the
  module topology (`ModuleTopology.continuousAdd`), hence measurable.
- `strict_measure_real_pos`: `0 < m.real (f.strict z 0)` for a Haar measure
  `m`. The strict lattice is open and contains `0`, so its mass is nonzero
  (`IsOpen.measure_pos`). It is compact (`latticeTopology`), so its mass is
  finite (`IsCompact.measure_lt_top`).

## Proof of `gradeKernelVolume_of_inputs`

Fix the hypotheses of `GradeKernelVolumeStatement`, and write \(V_z\) for
`G₀.gradeKernelVolume f hr hz`. `GradeKernelLieMassStatement` gives a Haar
measure `ν` with \(V_z\,a' = V_{z'}\,a\), where \(a=\nu(S_z)\) and
\(a'=\nu(S_{z'})\) are the real masses of the strict depth-zero lattices.
`LatticeMassProductStatement` for `ν`, rewritten with `lattice_measure_real`
at \(z\) and at \(z'\), gives \(n\,a\,a = n'\,a'\,a'\) with
\(n=|\text{grade}_{z,0}|\), \(n'=|\text{grade}_{z',0}|\). Since \(a,a'>0\)
(`strict_measure_real_pos`), taking square roots (`Real.sqrt_mul`,
`Real.sqrt_mul_self`) gives \(\sqrt n\,a=\sqrt{n'}\,a'\). Then
\[ V_z\sqrt n\cdot a a' = (\sqrt n\,a)(V_z a') = (\sqrt n\,a)(V_{z'} a)
   = (V_{z'} a)(\sqrt{n'}\,a') = V_{z'}\sqrt{n'}\cdot a a', \]
checked by `linear_combination`. Cancelling the positive factor \(a a'\)
(`mul_right_cancel₀`) gives \(V_z\sqrt n = V_{z'}\sqrt{n'}\).
