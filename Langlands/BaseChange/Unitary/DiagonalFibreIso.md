# Independent diagonal parameters on a field fibre

`DiagonalParameter.fibreIso` expresses the field fibre of the restricted diagonal similitude group as the unit group of $k\otimes_A\mathrm{Coeff}(R,E,n)$. Here $k$ is a field over the base ring $A$, $R$ is the multiplier ring and `Coeff` consists of one full coefficient tuple per reversal orbit together with the optional free multiplier.

The isomorphism follows from `DiagonalParameter.weilIso` by `AffineWeil.commWeilUnitFibreIso`. It uses the scalar trace and norm conditions, a nonzero coefficient factor, and finite free modules for the multiplier and coefficient rings. Under the étale hypotheses of `DiagonalInduced`, `DiagonalParameter.isInducedTorus` proves inducedness of this fibre using formal étaleness of the independent parameter algebra.
