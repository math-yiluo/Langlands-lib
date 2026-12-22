# The trace form for the signed adjoint

Let $E/F$ be a finite extension in characteristic zero, $\sigma$ an
$F$-automorphism of $E$ of order dividing two, and $S$ the signed adjoint
of `SignedDescent`. In size $n$, `signedTraceForm` is the $F$-bilinear form
$$
 B(X,Y)=\operatorname{Tr}_{E/F}\bigl(\operatorname{tr}(XY)\bigr).
$$
This normalization agrees with the field trace in `SignedDirectionsStatement`
when evaluated at the opposite unit shift.

`SignedTraceStatement` gives the algebraic properties needed to split the
pairing of `ExponentialFiltrationStatement`. The map $S$ preserves the unit,
reverses products, commutes with transpose, and squares to the identity.
On invertible matrices $S(g)=\theta(g)^{-1}$ for the signed twist $\theta$.
The form $B$ is symmetric and nondegenerate, is preserved by $S$, and pairs
the two opposite eigenspaces of $S$ to zero. It satisfies
$B([Z,X],Y)=B(Z,[X,Y])$ for the commutator bracket.

These identities follow from the signed antidiagonal matrix formulas,
cyclicity of matrix trace and the separable field trace pairing. They apply
to the ambient matrix space before choosing coordinates on either eigenspace.
