# Scalar equations for translated packet pairings

For an indexed tuple of units $u_j$, displacements $Y_j$ in an additive commutative monoid, and a multiset $A$ of $n$ nonzero eigenvalues, `IsHeightHeckeSolution` requires the equations
\[
 \sum_{|S|=i}\left(\prod_{j\in S}u_j\right)
 f\left(x+\sum_{j\in S}Y_j\right)=e_i(A)f(x),\qquad 0\leq i\leq n,
\]
at every $x$. Here $e_i$ denotes `elementaryCoefficient`. The index set for the tuple is finite. Its cardinality is unrestricted in the definition and equals $n$ in the application.

`isHeightHeckeSolution_datumTranslatePairing` derives these equations from vanishing of the packet pairing on `heightHeckeProfile` for every smooth compactly supported profile. The proof first commutes the finite linear combination with the packet sum, using summability from `GeneralLinearResidualDatumTranslation`. It then takes the same linear combination in the quotient $L^2$ space. Pairing with the fixed vector is linear in this slot. A test $h(\cdot-x)$ evaluated at $w-\sum_{j\in S}Y_j$ gives the translate at $x+\sum_{j\in S}Y_j$. Cancelling the common nonzero power of the square root of the residue cardinality removes the Hecke normalization.

`exists_continuous_heightHeckeSolution` applies this calculation to `exists_datumProfilePairing_differenceEquations` under its canonical summand, finite constituent and higher packet detection hypotheses. There is a single translated packet pairing, continuous by `continuous_datumTranslatePairing` and nonzero at zero, satisfying the equations at almost every finite place. The tuple concatenates the detecting blocks' spectra, with a common `datumHeckeShift` for the entries of each block. The spectrum on the right is the multiset sum for the supplied inducing family. The statement retains the section, profile and vector giving the pairing.
