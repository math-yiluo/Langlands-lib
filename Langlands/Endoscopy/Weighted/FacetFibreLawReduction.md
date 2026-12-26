# Single-field reduction of the fibre laws of heights

Module `Langlands.Endoscopy.Weighted.FacetFibreLawReduction`.

`FibreLawStatement` (module `Langlands.Endoscopy.Weighted.FacetHeightLawInputs`)
compares, across two fields, the fibre laws `Inherited.Parabolic.fibreLaw` of
`m g` on the grade kernel, where `m` is a graded translation and `g` an element
of the compact `U.compact.K`. The fibre law of `n` on a subgroup `K` at a height
`H` is the Haar mass of the `y ∈ K` for which `n y` has height `H`, divided by
the Haar mass of `K`. This module proves the single-field part: the fibre law
depends only on the grade maps and the central height of the translation `m g`,
so the statement is equivalent to its case `g = g' = 1`.

## Results

- `LocalParabolic.heightMass_mul_of_mem`: for `a ∈ K`,
  `heightMass K (n * a) H = heightMass K n H`. The set of `y ∈ K` with
  `height (n a y) = H` is the preimage under `y ↦ a y` of the set of `y ∈ K` with
  `height (n y) = H`, and the Haar measure `RationalLie.groupHaar` is left
  invariant (`measure_preimage_mul`).
- `Inherited.Parabolic.fibreLaw_mul_of_mem`: the same invariance for `fibreLaw`.
- `Chart.Coordinates.GradedTranslation.mul`: if `m` is a graded translation from
  `v` to `w` with grade maps `τ` and `g` one from `u` to `v` with grade maps `σ`,
  then `m * g` is one from `u` to `w` with grade maps `τ ∘ σ`. The adjoint action
  of a product is the composite (`map_mul`), and the action on the rational Lie
  algebra is a group action (`mul_smul`).
- `Inherited.At.gradeMap g d`: the additive automorphism `z ↦ red g • z` of the
  grade `t.grade v d` induced by an element `g` of the compact through its
  reduction to the residual group; as a function it is `U.gradePerm g d`
  (`gradeMap_eq_gradePerm`), so elements with the same permutations of the
  grades have the same grade maps (`gradeMap_eq_of_gradePerm_eq`).
- `Inherited.At.gradedTranslation`: every element `g` of the compact is a graded
  translation from `v` to itself with grade maps `gradeMap g`. It carries the
  depth bounds since it fixes the position (`At.full`); it preserves the
  lattices since `g` and `g⁻¹` do (`Compact.stable`); and its action on leading
  terms is the reduction (`Compact.equivariant`).
- `Inherited.At.valuationHeight_eq_zero`, `valuationHeight_mul`,
  `valuationHeight_mul_val`: elements of the compact have central height zero,
  and the central height is additive, so `m * g` has the central height of `m`.
- `Inherited.At.inv_mul_mem_gradeKernel`: two graded translations `m`, `m₁` from
  `v` with the same grade maps and the same central height satisfy
  `m⁻¹ * m₁ ∈ U.gradeKernel`. By `At.coset_iff`, `m⁻¹ * m₁` lies in the compact.
  Every element of a grade is the reduction of a lattice vector `X`
  (`reduce_surjective`). The grade maps send the reductions of
  `(m⁻¹ m₁) • X` and of `X` to the leading terms of `m₁ • X`, which agree, and
  the grade maps are injective; by `Compact.equivariant`, `m⁻¹ m₁` acts
  trivially on the grade.
- `Inherited.At.fibreLaw_eq`: in one field, two graded translations from `v`
  with the same grade maps and central height have the same fibre law on the
  grade kernel. Write `m₁ = m (m⁻¹ m₁)` and apply the two previous results.

## The translation form

`FibreLawTranslationStatement` is the case `g = g' = 1` of `FibreLawStatement`,
with the same hypotheses: for graded translations `m`, `m'` from `v` to `v'` in
the two fields with the same grade maps and the same central height, the fibre
laws of `m` and `m'` on the two grade kernels agree at every height. It is a
derived statement, not a statement of the source. It corresponds to the case of
a translation alone (the element of the fixer equal to `1`) in Waldspurger,
*Endoscopie et changement de caractéristique : intégrales orbitales pondérées*
(2009), Proposition 4.5 and Corollary 4.6 (pp. 1779–1783). The docstring of
`FibreLawStatement` says how that statement extends the source: it covers every
rational position and grade kernels in place of pro-unipotent radicals.

`fibreLawStatement_iff` proves `FibreLawStatement ↔ FibreLawTranslationStatement`.
The forward implication takes `g = g' = 1`. For the converse, `m * g` and
`m' * g'` are graded translations (`GradedTranslation.mul` with
`At.gradedTranslation`) with grade maps `τ ∘ gradeMap g` and `τ ∘ gradeMap g'`.
These agree because `g` and `g'` induce the same permutations of the grades.
The central heights of `m * g` and `m' * g'` are those of `m` and `m'`
(`valuationHeight_mul_val`).

What this module does not establish: the cross-field comparison itself. In the
source, that comparison evaluates the integral in the Iwahori–Hecke algebra.
