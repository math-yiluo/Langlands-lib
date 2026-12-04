# Local period bases in complex abelian families: proof

The theorem `Langlands.AbelianScheme.complexPeriodFamilies` proves
`Langlands.AbelianScheme.ComplexPeriodFamiliesStatement`: for every complex exponential system
`u`, every abelian scheme `A` over a base `S` that is smooth, separated and quasi-compact over
`ℂ`, and every complex point `p` of `S`, there is a `ComplexPeriodNeighborhood A u p`. The
quasi-compactness hypothesis is not used.

## Route

The proof follows the description in Grothendieck, SGA 7 I, Exposé IX, §13.1.1–13.1.5: near
`p` the fibres of `A` carry a relative exponential whose kernels form a local system of
integral lattices; a local integral basis, extended by real scalars, gives real coordinates in
which multiplication by `i` varies continuously, endomorphisms act by locally constant integral
matrices, and dividing the basis sections by `n` and exponentiating gives the torsion sections.
The implementation does not use analytic spaces or Lie algebras. It goes through the following
modules, each with its own page.

1. `Langlands.Analysis.LocalGroupLawExponential`: for a `C²` family of local commutative group
   laws `μ q` on a complex normed space, a local exponential `localExp μ q` built by doubling,
   `localExp μ q v = lim Q^n(2^{-n} v)` with `Q(x) = μ q x x`, with a local inverse
   `localLog`, both jointly continuous in `(q, v)`, and derivative of `localExp` at `0` equal to
   the identity.
2. `Langlands.Analysis.SubmersionAdaptedChart`: a submersion with a section is a projection in
   a suitable chart (inverse function theorem).
3. `Langlands.AlgebraicGeometry.PointManifold.Analytic.RegularC2Families` and
   `...Analytic.PointCharts`: `C²` families of complex points of schemes, defined through local
   values of regular functions, and charts at the complex points of smooth schemes from the
   Library's regular atlases.
4. `Langlands.AbelianScheme.ComplexFamilyLocalLaw`: in adapted charts of `S` at `p` and of the
   total space at the zero point over `p`, the group laws of the fibres form a `C²` family of
   local commutative group laws `D.law` (this step uses that the base is separated).
5. `Langlands.AbelianScheme.ComplexFamilyExponential`: fibre exponentials
   `W.exp q : K → A_q(ℂ)` for `q` in a neighbourhood `W.qball` of `p`, homomorphisms, injective
   near `0`, jointly continuous, with a local logarithm on the total space.
6. `Langlands.AbelianScheme.ComplexFamilyComparison`: for every complex exponential `e` of a
   fibre, a `ℂ`-linear isomorphism `W.cmpEquiv hq e : ℂ^{dim e} ≃ K` with
   `W.exp q ∘ cmpEquiv = e.exp`; it identifies the period lattice of `e` with the kernel of
   `W.exp q`.
7. `Langlands.AbelianScheme.ComplexFamilyPeriods`: frames (an integral basis `c` of the kernel
   over `p` with real coordinates `κ`), continuous lattice sections `sec j q` through `c j`, and
   generation of the kernels near `p` by these sections (tube lemma on `[0, 1]^r`, Hausdorffness
   of the complex points of the total space).
8. `Langlands.AbelianScheme.ComplexFamilyPeriodBases`: the period bases `F.perBasis hq e`
   obtained from the sections, and formulas for the complex-structure matrix, the endomorphism
   matrices and the torsion points in terms of the real coordinates `F.coords q` with respect to
   the sections.

## This module

- `frameCoords e b` and `frameOf e b`: for a complex exponential `e` of the fibre over `p` and a
  basis `b` of its period lattice, the frame with vectors `c j = cmpEquiv (b j)` and real
  coordinates `κ = (coordinates in the real basis b.ofZLatticeBasis ℝ) ∘ cmpEquiv⁻¹`. `κ` is
  continuous (a linear map of finite-dimensional spaces), real-homogeneous and injective,
  `κ (c j)` is the `j`-th standard basis vector, `c j` lies in the kernel over `p` by
  `mem_periodLattice_iff`, and every element of the kernel is the image of a period, hence an
  integral combination of the `c j` (`Basis.sum_repr`).
- `Frame.exists_nbhd` (for `S` separated): an open, path-connected `U ∋ p` with `F.Gen q` for
  all `q ∈ U`. By `eventually_gen` and continuity of the inverse base chart `cS.ofCoord` at the
  coordinates of `p`, the image under `cS.ofCoord` of a small ball around these coordinates
  works. It is open because it equals the set of points of the chart source whose coordinates
  lie in the ball, and it is path-connected as the continuous image of a convex ball.
- `Frame.continuous_complexStructure`: by `complexStructure_eq`, the complex-structure matrix
  at `q` has entries `F.coords q (I • sec j q) i`, which are continuous by
  `continuousAt_coords` and `continuousAt_sec`; `continuous_subtype_of_continuousAt` restricts
  to `U`.
- `Frame.continuous_endomorphism`: an integer-valued function on `U` is continuous if its cast
  to `ℝ` is (`Int.isClosedEmbedding_coe_real`). By `endMatrix_eq` that cast is
  `F.coords q (W.endLin u f q (sec j q)) i`, continuous by `continuousAt_apply` applied to the
  intertwining `expTot_endLin` with the continuous map `(· ≫ endTot f)`
  (`continuous_rationalSchemePointMap`), and `continuousAt_coords`.
- `Frame.continuous_torsion`: by `fiberPoint_torsion`, the torsion point at `q` is
  `W.expTot q ((n : ℂ)⁻¹ • sec i q)`, continuous by `continuousAt_expTot_comp`.
- `Frame.periodNeighborhood`: assembles these into a `ComplexPeriodNeighborhood A u p` with
  neighbourhood `U`, rank `r` and period bases `F.perBasis (hgen q) (u.obj A_q)`.
- `complexPeriodFamilies`: chart data at `p` exist because `S` is smooth
  (`nonempty_chartData`), a window because `S` is separated (`nonempty_window`); the period
  lattice of `u.obj A_p` is a free `ℤ`-module of finite rank (`ZLattice.module_free`), so
  `Module.finBasis` gives a basis `b`; then `frameOf`, `exists_nbhd` and `periodNeighborhood`
  give the neighbourhood.
