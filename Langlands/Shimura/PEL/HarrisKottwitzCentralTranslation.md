# Central translation in the real Harris charts

The matrix of a point in the compact real centre is a scalar matrix at each real place.
Multiplication by that point rescales the eigenvalues by a nonzero scalar at each place,
with the corresponding change in the similitude multiplier. The eigenspaces and root
multiplicities give the same Kottwitz centralizer sign after this relabeling.

Let \(z\) be a central point of multiplier of absolute value one. Translation
by \(z\) carries the stable class of \(\gamma\) onto the stable class of
\(z\gamma\). The real centralizers on the norm-one group coincide, as do the
skew-adjoint matrix subspaces on which the trace densities are defined. For
semisimple representatives, the nondegenerate trace form fixes the centralizer
Haar measure at the given density scale. Uniqueness of the compatible quotient
measure then identifies the two orbital integrals after translating the test
function.

With a Haar measure on the norm-one group, `StableClassMeasures.centralMul`
translates the finite enumeration and chooses normalized measures for the
translated representatives at density scale \(1\). If the original
enumeration also has density scale \(1\),
`exists_stableClassMeasures_central_mul` sums the ordinary integral identities
with their common signs. It gives the signed stable integral at \(z\gamma\) of
\(f\) as the signed stable integral at \(\gamma\) of \(g\mapsto f(zg)\).

This is the real central translation used with the orbital integrals of Kottwitz,
*On the λ-adic representations associated to some simple Shimura varieties*, Invent.
Math. 108 (1992), §§3–4, pp. 659–661. The Library's source identifier is
`kottwitz-1992-lambda-adic-simple-shimura`, SHA-256
`749af5541a59187e6f9d1089dec9a0e591a2059173da739c7384ff3a7d0dd799`.
