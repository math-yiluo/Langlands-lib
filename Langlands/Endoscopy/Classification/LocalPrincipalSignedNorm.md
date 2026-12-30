# Comparing chambers of paired torus coordinates

`PrincipalCuts.SignedNormChambersStatement` gives sufficient conditions
for three geometric comparisons in the principal case. It combines
`LeviCoordinates.MatrixChamberStatement` with `ClassicalTits.SignedChamberStatement`.
The motivation is the comparison of corresponding split central elements
in Xu, *On the cuspidal support of discrete series for p-adic quasisplit
Sp(N) and SO(N)*, Appendix C. The conditions on the geometric matrix
coordinates and their lifts are internal to this application.

## Paired coordinates

Use two non-linear coordinate kinds from `ClassicalTits`, each with
\(n\) pairs and possibly one fixed position. The kinds describe indexing
of the matrices, so one can also use paired indexing for a twisted general
linear source. The base field of the norm chart has a topology. The matrix
coordinates take values over one normed field \(K\).

`PairedWeights` assigns strictly decreasing block weights between
\(b\) and \(-b\) with both endpoints attained if there are blocks.
Reversal of positions negates the weight. The two sides use the same
bound \(b\geq0\), the same scale \(0<\|\pi\|<1\), and the same weights
at corresponding left positions. A `PairedDiagonal` has inverse entries
at reversed positions and norm one at any fixed position. Correspondence
of two such lists requires equality of norms at the left positions.

There is one matrix coordinate per chart, in the sense of `WeightMatrices`.
Write \(X\) for the source chamber and \(Y_j\) for the target chamber at
label \(j\), all defined by the simultaneous power tests. The label
family is arbitrary.

## Three comparisons

1. For Levi points whose ambient matrices have corresponding paired
   diagonals in the specified order, membership in \(X\) is equivalent to
   membership in \(Y_j\). This compares the pinned Levi representatives
   used in `NormLineStatement`.
2. Suppose distinct target labels \(i,j\) have matrix values related
   everywhere by \(V_j=g^{-1}V_i g\), with
   \(\rho_i(x)^{-1}g\rho_j(y)\) outside the common block diagonal
   subgroup for all geometric group elements \(x,y\). Then a geometric
   target point can enter at most one label. This condition concerns the
   representations on group elements and the change of coordinates. It
   can distinguish two orientations without asking for a rational
   conjugator.
3. Suppose the following hypotheses hold for each parameter of the
   ambient norm torus, with associated source and target points \(p,q\).
   Then `NormChambers` holds for entry into \(X\) and the \(Y_j\).
   Thus on the parameters with a strongly regular rational target
   representative, \(p\) enters \(X\) if and only if \(q\) enters
   some \(Y_j\).

For the third comparison assume corresponding lists \(d,e\) displaying
the source and each target matrix up to permutation. A signed permutation
*lifts* if there is a geometric conjugate of the ambient point in the
image of the Levi space whose matrix is diagonal in the order given
by the signed row map. This definition puts no chamber restriction on
the Levi point. Every signed permutation must lift on the source. On
the target it must either lift at some label, or there must be a
zero-weight left position and lifts at some labels for every permutation
of opposite flip parity. The latter alternative permits a parity
restriction in the presence of a zero-weight pair.

The lifting hypotheses are separate from the disjointness hypothesis.
In particular the third criterion does not cover an empty family of
target labels. The statement leaves construction of the matrix
coordinates and verification of the geometric lifts to the particular
norm chart.
