# Descent of the geometric model lattice and the test chart comparisons

This module collects two facts about the geometric Lie lattice of a smooth
integral model and reduces both conclusions of
`Langlands.Endoscopy.Weighted.Facet.TestLatticeStatement` to one coordinate
description of that lattice.

Throughout, `F` is a nonarchimedean local field, `K` its separable closure with
the extended additive valuation `ν`, and `B` a smooth integral model over
`𝒪[F]` of an affine group `G` locally of finite type over `F`. The geometric
lattice `LocalModel.geometricLattice B` is the `𝒪_K`-span, inside the Lie
algebra `Lie(G)(K)`, of the scalar extensions of the rational lattice
`RationalLie.lattice B = Lie(B)(𝒪[F])`.

## Descent and Galois stability

- `LocalModel.mem_integer_of_value`: an element `c` of `F` with
  `0 ≤ ν(c)` lies in `𝒪[F]`. The valuation on `K` restricts on `F^×` to the
  normalized order of `F`.
- `LocalModel.integralBasis`: a basis `b₀` of the free `𝒪[F]`-module
  `Lie(B)(𝒪[F])` (it is a lattice because `B` is smooth) extends to an
  `F`-basis `b` of `Lie(G)(F)` and then to `K`-coordinates
  `e : Lie(G)(K) ≃ Kⁿ`; the geometric lattice is exactly the set of vectors
  all of whose coordinates have nonnegative valuation.
- `LocalModel.extend_mem_geometricLattice_iff`: for `y` in `Lie(G)(F)`, the
  extension of `y` to `K` lies in the geometric lattice if and only if `y`
  lies in the rational lattice. Write `y = Σ zᵢ bᵢ` with `zᵢ ∈ F`; the
  coordinates of its extension are the `zᵢ`, so integrality of the coordinates
  means `zᵢ ∈ 𝒪[F]` by the first item.
- `LocalModel.galois_mem_geometricLattice_iff`: an automorphism `σ` of `K`
  over `F` maps the geometric lattice onto itself. In the coordinates of
  `LocalModel.integralCoordinates`, `σ` acts coordinatewise and preserves the
  valuation.

## Reduction of the test lattice comparisons

Fix a test pinning `a` of the local Levi datum `C` and an expansion `e` of its
chart. The hypothesis of the following results, called the coordinate
description below, says that a vector `x` of `Lie(C.G)(K)` lies in
`C.geometricLattice` exactly when all toral and all root coordinates of `x`
in the chart expansion have nonnegative valuation.

- `TestPinning.expand_symm_smul_root`: a multiple `z • e.chart.root b` has
  toral coordinate `0` and root coordinate `Pi.single b z`.
- `TestPinning.smul_root_mem_iff`: under the coordinate description,
  `z • e.chart.root b` lies in the geometric lattice if and only if
  `0 ≤ ν(z)`.
- `TestPinning.lattice_eq_of_expansion`: under the coordinate description,
  for every system `f` of rational coordinates of the chart, the chart lattice
  `f.lattice 0 0` equals `RationalLie.lattice C.B`. By
  `Chart.Coordinates.splitBound_iff`, membership in `f.lattice 0 0` is the
  split bound at position and depth zero, which is the integrality of all
  chart coordinates of the extension; the coordinate description and the
  descent lemma turn this into membership in the rational lattice.
- `TestPinning.shift_eq_zero_of_expansion`: under the coordinate description,
  every shift of a transport realized by the chart vanishes. For a tame
  operator `τ`, choose an automorphism `σ` of `K` realizing it
  (`exists_realizedBy`); `Chart.Realizes.multiplier` gives a scalar `c` with
  `σ(e.chart.root b) = c • e.chart.root b'`, lying in the graded piece of
  degree `t.shift τ b` with nonzero residue `t.residue τ b`, so that the
  valuation of `c` is exactly the shift (`TameGrading.val_eq`). Both chart
  root vectors lie in the geometric lattice and are primitive there
  by `TestPinning.smul_root_mem_iff`, and `σ` preserves the lattice in both
  directions, so `c` and `c⁻¹` both have nonnegative valuation and the shift
  is zero.
- `TestPinning.testLattice_of_expansion`: both conclusions of
  `TestLatticeStatement` for `(C, a, e)` under the coordinate description.
