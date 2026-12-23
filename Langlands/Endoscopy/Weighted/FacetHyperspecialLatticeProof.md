# The chart lattice of a primitive test pinning at the origin

Let `C` be an integral local Levi datum (`C.Integral`) over the nonarchimedean local field `F`,
with separable closure `K`, normalized additive valuation `ν` on `K`, group `G` and integral
model `C.B`. Let `O` be the valuation ring `extensionIntegers F K` of `K`. Let
`a : TestPinning C` and let `e` be an expansion of the pinning data `a.data P` along a word `w`.
Its chart `e.chart` identifies pairs `(X, z)` of a toral point `X : ToralPoint D K` and root
coordinates `z` with the Lie algebra of `G` over `K` through `e.chart.expand`.

## Statements

Both theorems take two hypotheses on `a` and `e`:

- (T) every toral vector with integral coordinates lies in the geometric lattice: if
  `0 ≤ ν (X χ)` for every character `χ`, then `e.chart.expand (X, 0) ∈ C.geometricLattice`;
- (L) every simple lift `a.m.simpleLift j` of the Kostant root maps of `a` is the coefficient
  point `AffineWeil.sectionsCoeffEquiv K G_K g` of an integral point `g` of the base change
  `C.B.baseChange O K`.

- `TestPinning.mem_iff_of_lift`: under (T) and (L), a vector `x` lies in
  `C.geometricLattice` if and only if its chart coordinates `(X, z) = e.chart.expand⁻¹ x`
  satisfy `0 ≤ ν (X χ)` for all `χ` and `0 ≤ ν (z b)` for all `b`.
- `TestPinning.testLattice_of_lift`: under (T) and (L), the two conclusions of
  `TestLatticeStatement` hold for `e`. For every system `f` of rational coordinates of the
  chart, the lattice `f.lattice 0 0` at position and depth zero is the rational model lattice
  `RationalLie.lattice C.B`. Every transport `t` realized by the chart has `t.shift τ b = 0`
  for all tame operators `τ` and indices `b`.
- `TestPinning.mem_iff_of_toral` and `TestPinning.testLattice_of_toral`: the same two
  results under the hypotheses of `TestLatticeStatement` (`WaldspurgerGood N (ringChar k)` and
  `Module.finrank ℤ D.X ≤ N`) and (T) alone. Hypothesis (L) is discharged.
- `TestPinning.mem_iff_of_integral`: the coordinate description under the hypotheses of
  `TestLatticeStatement` alone. Both (T) and (L) are discharged.
- `testLatticeStatement`: a proof of `TestLatticeStatement` from the module
  `FacetHyperspecial`. For every good residue characteristic, integral `C`, test pinning `a`
  and expansion `e`, each system of rational coordinates has lattice `RationalLie.lattice C.B`
  at position and depth zero, and each realized transport has zero shifts.

## Proof

`TestPinning.mem_iff_of_lift` assembles the coordinate description from three parts with
`TestPinning.mem_iff_of_parts` (module `FacetHyperspecialLattice`):

- toral part: `TestPinning.toral_nonneg_of_mem` gives the converse of (T), so (T) becomes an
  equivalence;
- root lines: `TestPinning.smul_root_mem_iff_of_lift` (module `FacetHyperspecialRootLines`),
  applied to `O`, the description `integers_iff` of `O` as the elements of nonnegative
  valuation, and (L);
- splitting: `TestPinning.split_mem` (module `FacetHyperspecialLattice`), applied to the
  fibrewise maximal split torus of `C.B.baseChange O K` provided by `exists_integralSplitTorus`
  (module `FacetHyperspecialSplit`), whose generic fibre is the split maximal torus of `a.p`.

`TestPinning.testLattice_of_lift` is `TestPinning.testLattice_of_expansion`
(module `FacetHyperspecialDescent`) applied to `TestPinning.mem_iff_of_lift`.

`TestPinning.mem_iff_of_toral` applies `TestPinning.mem_iff_of_lift` with (L) given by
`TestPinning.exists_integral_simpleLift` (module `FacetHyperspecialSimpleLift`). That theorem
needs `2 ≠ 0` in `K`. The residue characteristic `p` of `F` is a prime with `N + 2 ≤ p`, and
the root datum has a root, so its rank is positive and `p > 2`; this is
`InitialExpansion.two_ne_zero_of_good`, evaluated at the index of `j` in `D.I` given by the
Levi coordinates `a.L`. `InitialExpansion.two_ne_zero_closure` carries `2 ≠ 0` from the
residue field to `K`. `TestPinning.testLattice_of_toral` is `TestPinning.testLattice_of_expansion`
applied to `TestPinning.mem_iff_of_toral`.

Hypothesis (T) is `TestPinning.toral_mem_of_integral` (module `FacetHyperspecialToral`). It
uses the fibrewise maximal split torus of `C.B.baseChange O K` from `exists_integralSplitTorus`:
a toral vector with integral coordinates is the image of a tangent vector of that torus over
`O`, so it lies in the geometric lattice. `TestPinning.mem_iff_of_integral` is
`TestPinning.mem_iff_of_toral` with this (T). `testLatticeStatement` introduces the data of
`TestLatticeStatement` and applies `TestPinning.testLattice_of_toral` with the same (T).

The `O`-algebra structures and the henselian and residue instances on `O` are those declared in
`FacetHyperspecialSplit` (`splitIntegerAlgebra`, `splitScalarTower` and the others), activated
locally.
