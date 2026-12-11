# Existence of normalized self-intertwiners at unitary unramified characters

This file states the proposition
`Langlands.BaseChange.Unitary.PrincipalSeries.UnramifiedNormalizedSelfIntertwinerExistence`
and does not prove it.

## Statement

The proposition is attached to a `RationalBorelModel` together with a `RationalRootModel` for
the root coordinates `R` (see [SimilitudeUnitaryIrreducibility](SimilitudeUnitaryIrreducibility.md)).
It says: for every unitary unramified character \(\chi\) of the inducing torus and every Weyl
element \(w\) in the stabilizer \(W_\chi\), there is an equivariant endomorphism \(A\) of the
normalized principal series \(I(\chi)\) such that

- `IsNormalizedSelfIntertwiner R χ w A` holds: \(A\) is the limit, along the real radial
  deformation \(\chi_s\) of \(\chi\) into the convergence cone, of Casselman's intertwining
  integral for a representative of \(w\) divided by the spherical scalar \(c_w(\chi_s)\),
  evaluated in the compact picture on the distinguished level; and
- \(A\) fixes every standard spherical vector of \(I(\chi)\).

## Source

Keys, *Reducibility of unramified unitary principal series and class-1 representations*,
Math. Ann. 260 (1982), §2, p. 398: the operators
\(\mathcal A(w,\lambda)=c_w(\lambda)^{-1}A(w,\lambda)\) converge in a cone and continue
analytically to every unitary \(\lambda\); for \(w\in W_\lambda\) they are self-intertwiners of
\(\operatorname{Ind}\lambda\). The spherical normalization is Casselman, *The unramified principal
series of p-adic groups I. The spherical function*, Compositio Math. 40 (1980), Theorem 3.1,
p. 397: the standard intertwining operator sends the normalized spherical vector of
\(I(\chi)\) to \(c_w(\chi)\) times that of \(I(w\chi)\), with \(c_w\) the product of the
rank-one factors `RootData.rankOneC` over the inversions of \(w\) (`RootData.c`). Dividing by
\(c_w\) therefore fixes the spherical vector, and the limit at the unitary point exists because
the normalized operators are holomorphic there.
