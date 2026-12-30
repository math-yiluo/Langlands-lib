# Smooth characteristic polynomial parameters on the orbital quotients

For the support and germ topology of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, I.5.2,
one needs to localize orbital evaluations near the prescribed
semisimple set. This module constructs smooth parameters for the
singleton of a rational semisimple origin \(c\) fixed by every
geometric twisted conjugation.

Let \(\rho\) be a matrix representation of dimension \(n\) over the
archimedean field. `coordinates_smooth` proves smoothness over
\(\mathbb R\) of the lower characteristic coefficients of
\[
 \rho(\pi(x))\rho(c^{-1})-I
\]
for any continuous homomorphism \(\pi\) from a Hausdorff locally compact
finite dimensional real Lie group to the group of rational points.
Continuity of the rational matrix gives continuity into the units of
the matrix algebra. `LinearLieGroup.finiteDimensionalUnitHomSmooth`
then proves smoothness of this homomorphism. Each characteristic
coefficient is the evaluation of the corresponding universal polynomial
on the entries, so smoothness follows by polynomial induction.
For rational points of a finite type affine group with real Lie charts,
`coordinates_smooth_map` deduces finite dimensionality of the model
space from local compactness.

For a closed matrix embedding the zero fiber equals the set of points
with semisimple part \(c\) by `CentralChart.coordinates_fiber`.
Taking \(\pi\) to be the identity gives `CentralChart.source`, an
orbital parameter with cutoffs at finite subsets of the coordinate
space. Taking \(\pi\) to be the auxiliary projection gives
`CentralChart.target`, an instance of `ArchIntegrals.TargetFibers`
for the singleton. The projected representatives are geometrically
conjugate, and the Jordan parameter condition comes from
`coordinates_jordan`. The membership test on semisimple points uses
the fixed point characterization of `jordanBase`.

`source_smooth`, `auxiliary_smooth` and `stable_smooth` apply the
smooth parameter constructions of `ArchParameter` to these maps.
They give cutoffs at the indicated support and multiplication of row
values by any smooth complex function of the coordinates, for the
respective orbital quotients with the stated convergence hypotheses.
On the two auxiliary quotients the support is pulled back from
downstairs. There is no claim of separation of other semisimple classes.
