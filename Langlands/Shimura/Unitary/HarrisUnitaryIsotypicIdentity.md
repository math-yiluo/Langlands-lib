# Isotypic polynomial identities for the Harris unitary group

Let \(I\) be a finite index set with decidable equality, let \(d\in I\), and
let \(n\) be a natural number. Write \(G=\texttt{HarrisUnitaryGroup}\ n\ I\ d\)
and \(K=\texttt{harrisUnitaryK}\ n\ I\ d\). The distinguished factor of
\(G\) preserves the signature matrix \(J_{n,n-1}\), and every other factor
preserves \(J_{n,n}\). At \(n=0\) the matrix groups are trivial.

`HarrisUnitaryIsotypicIdentityStatement` asserts
`Analysis.HasIsotypicPolynomialIdentities μ K` for every measure \(\mu\) on
the Borel \(\sigma\)-algebra of \(G\). The theorem `harrisUnitaryIsotypicIdentity`
proves this statement.

## Proof

For one signature factor with signature matrix \(J\), the map
\(\theta(x)=JxJ\) is a real star algebra automorphism. The equation for a
matrix \(a\) to preserve \(J\) gives \(\theta(a^*)=a^{-1}\). It follows that
the group is stable under adjoint and that
\(\theta(aa^*)=(aa^*)^{-1}\). The positive square root \(p=(aa^*)^{1/2}\)
is invertible. The nonnegative matrices \(\theta(p)\) and \(p^{-1}\) have
equal squares, so `CFC.sqrt_sq` gives \(\theta(p)=p^{-1}\). This places
\(p\) in the signature group. The matrix \(k=p^{-1}a\) also belongs to this
group, is unitary, and satisfies \(ak^*=p\). This verifies the polar
condition of `IsStarPolar`. The signature equation is closed in the ambient
matrix space and hence defines a closed set relative to the invertible
matrices.

The proof identifies \(G\) with the product of the signature groups by
evaluating each component. The product is embedded as block diagonal
matrices. `isStarPolar_range_blockHom` gives the star-polar condition for
the image. A block diagonal matrix is unitary exactly when each block is
unitary. The compact subgroup comparison identifies its unitary preimage
with \(K\).

This is the Harris group instance of
`Archimedean.hasIsotypicPolynomialIdentities_of_isStarPolar`. That criterion
supplies the polynomial identity after the matrix embedding and the
unitary preimage have been verified.
