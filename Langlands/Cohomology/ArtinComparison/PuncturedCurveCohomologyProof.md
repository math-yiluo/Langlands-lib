# Constant-coefficient cohomology of punctured complex curves

`puncturedCurveCohomology` proves `PuncturedCurveCohomologyStatement`. For a complex
scheme \(Y\) with the stated curve compactification and a finite \(R\)-module
\(M\), the ordinary cohomology of the constant sheaf with value \(M\) on
\(Y(\mathbf C)\) is zero in degrees at least two and finite in degrees zero and
one.

The proof uses `exists_finiteBranchedCover_complexPoints` to give the Hausdorff
space \(Y(\mathbf C)\) a finite branched projection to \(\mathbf C\).
`PlaneBranchedCover.good_top` applies the Mayer–Vietoris calculation for this
projection to an injective resolution of the sheaf of locally constant
\(M\)-valued functions.

`OpenMayerVietoris.isoOrdinaryTop` identifies the cohomology of the complex of
global sections of that resolution with ordinary sheaf cohomology.
`ContractibleConstantSheafProof.nonempty_iso` identifies the locally constant
function sheaf with the constant sheaf in the statement for any space.
The proof transports finiteness through the resulting isomorphisms in
degrees zero and one. In degree \(n+2\), every class in the resolution
cohomology is zero. Its module is therefore a zero object, and the same
holds for the ordinary cohomology by the isomorphism.
