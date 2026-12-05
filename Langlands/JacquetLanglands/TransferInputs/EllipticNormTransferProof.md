# The elliptic norm of a square-integrable character on \(D^\times\)

`Langlands.JacquetLanglands.ellipticNormTransfer` proves
`EllipticNormTransferStatement.{u, uV, uW}`. Let \(F\) be a nonarchimedean
local field of characteristic zero and \(D\) a finite-dimensional central
division algebra over \(F\) with its \(F\)-module topology and \(\dim_F D=n^2\).
Let \(\pi\) be an irreducible representation of \(\mathrm{GL}_n(F)\) that
is square-integrable modulo the center. Let \((\tau_j)_{j\in J}\) be a finite
family of pairwise inequivalent irreducible admissible representations of
\(D^\times\) and \(a_j\) complex coefficients.

Suppose that at every corresponding pair of a regular elliptic \(g\) in
\(\mathrm{GL}_n(F)\) and a regular \(g'\) in \(D^\times\), the local character
values satisfy \(\Theta_\pi(g)=\sum_j a_j\Theta_{\tau_j}(g')\). Then
\(\sum_j |a_j|^2=1\). The field and division algebra are in `Type u`, the
split representation carrier is in `Type uV`, and the division representation
carriers are in `Type uW`. The finite index type \(J\) is in `Type`.
See the [character-value formulation of the statement](EllipticNormTransfer.md#the-statement).

## Proof

`BaseChange.ellipticOrbitalCoefficient` computes the elliptic orbital integral of
a split square-integrable coefficient. `BaseChange.ellipticCoefficientTrace`
computes the integral of a split character against the conjugate coefficient on
the elliptic locus. `divisionEllipticOrthogonality_of_splitCoefficients` uses
these two formulas to obtain elliptic character orthogonality on the split side
and carries the pairing to \(D^\times/Z(D^\times)\) by matching the normalized
Weyl integrals.

`ellipticNormReduction` uses the diagonal of this pairing for Haar probability
on the division central quotient. The transported character therefore has
squared norm one. The constituents with nonzero coefficients have the same
unitary central character. On the conull set of regular cosets, expanding the
squared norm and applying Schur orthogonality to these constituents gives
\(\sum_j |a_j|^2\).

This is the local squared-norm calculation in Deligne–Kazhdan–Vignéras,
*Représentations des algèbres centrales simples p-adiques* (1984), §B.1.f,
printed p. 81 (PDF p. 85), in the matched-degree setting of Introduction §a,
printed p. 33 (PDF p. 37). Literature ID
`bdkv-1984-representations-local-field`, SHA-256
`c1a4b4bd79575b5b41c15e1dacaf9a8094bd05c189efed06e27c62a64d22fcc3`.
