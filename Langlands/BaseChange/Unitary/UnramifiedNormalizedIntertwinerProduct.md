# Projective multiplicativity of normalized self-intertwiners

This file states the proposition
`Langlands.BaseChange.Unitary.PrincipalSeries.UnramifiedNormalizedSelfIntertwinerProduct`
and does not prove it.

## Statement

For a `RationalBorelModel` with a `RationalRootModel` for `R`, every unitary unramified
character \(\chi\), and stabilizer elements \(w,v\in W_\chi\): whenever \(A\), \(A'\), \(A''\)
are normalized self-intertwiners of \(I(\chi)\) (in the sense of `IsNormalizedSelfIntertwiner`,
see [SimilitudeUnitaryIrreducibility](SimilitudeUnitaryIrreducibility.md)) for \(w\), \(v\) and
\(wv\) respectively, there is a nonzero complex number \(z\) with \(A''=z\,A\circ A'\).

The statement quantifies over all normalized operators, not over chosen ones. Normalization
fixes the operator up to the choice of representative of the Weyl element and of the
deformation direction, and these choices change it at most by a scalar, so the statement
contains the projective cocycle relation for any family of normalized operators.

## Source

Keys, *Reducibility of unramified unitary principal series and class-1 representations*,
Math. Ann. 260 (1982), §2, p. 398: with suitable representatives the normalized operators
satisfy \(\mathcal A(w_1w_2,\lambda)=\mathcal A(w_1,w_2\lambda)\,\mathcal A(w_2,\lambda)\) with no
condition on the lengths of \(w_1,w_2\); for \(w_2\in W_\lambda\) this is the composite of two
self-intertwiners of \(\operatorname{Ind}\lambda\). Without the choice of representatives the
relation holds up to a nonzero scalar.
