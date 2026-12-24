# The height-zero fixer of the origin of the test chart is the model subgroup

This module proves `TestFixerStatement` (module `Langlands.Endoscopy.Weighted.FacetHyperspecial`) as the theorem `testFixer`. It combines the following modules to identify the model subgroup with the fixer of the origin of a test chart:

- `Langlands.Endoscopy.Weighted.FacetHyperspecialFixer`: at the origin, fixing the Lie filtration reduces to its depth-zero term, and points of the model fix the origin;
- `Langlands.Endoscopy.Weighted.FacetHyperspecialDescent`: the comparison of rational and geometric model lattices;
- `Langlands.Endoscopy.Weighted.LatticeStabilizerIntegral`: integral points of a hyperspecial model are the height-zero stabilizers of its Lie lattice;
- `Langlands.Endoscopy.Weighted.FacetHyperspecialLatticeProof`: the coordinate description of the geometric lattice in the chart of a test pinning, `TestPinning.mem_iff_of_toral`;
- `Langlands.Endoscopy.Weighted.FacetHyperspecialToral`: toral vectors with integral coordinates lie in the geometric lattice, `TestPinning.toral_mem_of_integral`.

Throughout, `C : LocalLevi π ρ S`, `a : TestPinning C`, and `e` is an expansion of `a.data P`. The chart `e.chart` has the group `C.G` of `C`. `K` is the separable closure of `F` and `ν` its valuation `LocalField.algebraicExtensionAddValuation F K`.

## The depth-zero box and integral coordinates

`splitBound_zero_iff_of_expansion`: suppose the geometric lattice is cut out by integrality of the chart coordinates, that is,
$$x \in C.\mathrm{geometricLattice} \iff \big(\forall \chi,\ 0 \le \nu((e.\mathrm{chart.expand}^{-1} x)_1(\chi))\big) \wedge \big(\forall b,\ 0 \le \nu((e.\mathrm{chart.expand}^{-1} x)_2(b))\big).$$
Then `e.chart.splitBound 0 0 X ↔ X ∈ C.geometricLattice` for every `X`. At the origin and depth zero, `Chart.splitBound` asks for valuation at least `0` on the same coordinates, because `rootDepth 0 0 b = 0` (`Chart.rootDepth_zero`). Unfolding the definitions turns one condition into the other.

## The reverse inclusion

`mem_integralPoints_of_fixes_zero`: assume `hA : ∀ X, e.chart.splitBound 0 0 X ↔ X ∈ C.geometricLattice`. Then every rational point `g` of `C.G` with `e.chart.Fixes 0 g` lies in `C.B.integralPoints`.

1. The model `C.B` is smooth (`C.smooth`), its generic fibre `C.G` is connected reductive (`C.redG`), and its special fibre is connected reductive (`C.special`). So `RationalLie.mem_integralPoints_iff` applies: it suffices that `g` has height zero and that `g • y ∈ RationalLie.lattice C.B ↔ y ∈ RationalLie.lattice C.B` for every rational Lie algebra element `y`.
2. Height zero is the first half of `Chart.fixes_zero_iff`.
3. Preservation of the rational lattice is `smul_mem_lattice_of_fixes_zero` of `FacetHyperspecialFixer`. Its second hypothesis is `LocalModel.extend_mem_geometricLattice_iff` for the smooth model `C.B`: `y` lies in the rational lattice exactly when its extension of scalars to `K` lies in the geometric lattice. That lemma uses `adjoint_naturality` for `F → K`, `extend (g • y) = Ad(g) (extend y)`. Then `hA` turns both memberships into depth-zero box conditions, and `Chart.fixes_zero_iff` relates those.

## Both inclusions

`mem_integralPoints_iff_fixes_zero`: under `hA`, a rational point `g` lies in `C.B.integralPoints` exactly when `e.chart.Fixes 0 g`. The forward implication is `fixes_zero_of_mem_integralPoints` of `FacetHyperspecialFixer`, the reverse one is `mem_integralPoints_of_fixes_zero`.

## The statement `TestFixerStatement`

`testFixer`: let `N` be a natural number with `WaldspurgerGood N (ringChar k)` (`hp`) and `Module.finrank ℤ D.X ≤ N` (`hN`), let `C` be integral (`hC : C.Integral`), `a : TestPinning C` and `e` an expansion of `a.data P` along a word `w`. Then for every rational point `g` of `C.G`, `g ∈ C.B.integralPoints ↔ e.chart.Fixes 0 g`.

Proof as implemented.

1. `TestPinning.toral_mem_of_integral C hC a e` shows that every toral vector `e.chart.expand (X, 0)` whose coordinates `X χ` have nonnegative valuation lies in the geometric lattice.
2. Given this, `TestPinning.mem_iff_of_toral hp hN C hC a e` is the coordinate description of the geometric lattice required by `splitBound_zero_iff_of_expansion`, which therefore gives `hA : ∀ X, e.chart.splitBound 0 0 X ↔ X ∈ C.geometricLattice`.
3. `mem_integralPoints_iff_fixes_zero a e hA g` is the claim.
