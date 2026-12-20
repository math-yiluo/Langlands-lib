# Comparing the GL block lifts with the absolute type A formula

`Langlands.Endoscopy.ClassicalTits.Linear.BlockStatement` applies the type A
coordinates of `TitsMatrix` to `GenericIntertwining.BlockModels.weyl` for the
standard parabolics of $\mathrm{GL}_n$ over a p-adic field. The field is the
field of entries of the general linear group, denoted by $E$ in the group
list of AGIKMS §1.2. This is the ordinary connected GL calculation with the
pinning of A.3.

For a block shape $B$, `level B` has entries the negatives of the zero-based
block indices. The torus is split. `action B σ` moves block $i$ to block
$\sigma(i)$ with no change of the position inside that block. Thus the
coordinate permutation uses `B.blockPermutation σ⁻¹`, since the shape of the
target reads block $\sigma^{-1}(j)$ at position $j$.

The statement asserts `Frame.Realizes` for the standard source Levi and,
for every block permutation, the relative condition for the indicated levels,
transport of Borel pairs by the existing lift, and equality of its matrix with
the formula of `TitsMatrix`. In type A the column sign counts inversions
beginning at that column, as in `NormalizedIntertwining.titsExponent`.

For every second block permutation $\tau$, the statement asserts composition
of the signed coordinate actions and existence of `Correction` for the actual
three `BlockModels.weyl` lifts of $\sigma$, $\tau$ on the permuted shape, and
$\tau\sigma$. This specifies the `LiftProduct` and the inverse of its central
factor by the cocharacter formula of AGIKMS §1.7 and A.6. There is no
length-additivity hypothesis on this comparison.
