# Assembly of the geometric endpoint from automorphic occurrence

`harrisEvenGeometricMultiplicityPurityAssembly` proves
`HarrisEvenGeometricMultiplicityPurityAssemblyStatement.{uV, uW}`. The
one-place datum supplies the division algebra, signature charts, and the local
conditions for automorphic occurrence. The second real place supplies the
common real-place hypothesis of the occurrence and Galois statements.

The proof applies `cuspidalAllLocalIrreduciblePresentationExistence` to the
supercuspidal presentation at the chosen finite place. Equality of the local
isomorphism classes transfers supercuspidality to the presentation with
factors in universe zero. The automorphic occurrence then supplies a transfer
with a nonzero fixed vector at the small level and a cohomological automorphic
finite part in degree `r`. The Galois statement uses this same transfer, vector
condition, and cohomological finite part to obtain the representation with
positive multiplicity.

`CuspidalSpectralPresentation.universeLift_spectralSystem` lifts the local
factors to universe `uW` while preserving the spectral system. The assembled
conclusion retains the representation, rank, multiplicity, and arithmetic
Euler polynomial identities supplied by the Galois statement.

The [statement page](HarrisCohomologicalTransferGaloisStatement.md) describes
the automorphic and arithmetic inputs from Clozel (1991), Théorème 5.3 and
§5.3, and Kottwitz (1992), Theorem 1 and §6.
