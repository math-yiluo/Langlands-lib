# The positive transfer factor under tame Howe factorization

Let \(K/F\) be finite separable with \(F\) a nonarchimedean local field, and
let \(E\) be an intermediate field. Suppose \(\gamma\in K^\times\) generates
\(K/F\) and \(\gamma=\delta y\), where \(y\) is a principal unit in
\(\mathcal O_K\) and \(\delta^N\in F^\times\) for some \(N\) invertible in
\(\mathcal O_F\). Write \(D=F(\delta)\). The element \(y\) generates
\(K/D\) because \(D(y)\) contains \(\gamma\). It also generates \(K/ED\).

`howeFactorizationTransferMagnitude` proves
`HoweFactorizationTransferMagnitudeStatement`. The positive factor for
multiplication by \(\gamma\) in \(F\subseteq E\subseteq K\) equals the
positive factor for multiplication by \(y\) in \(D\subseteq ED\subseteq K\).
The matrices use arbitrary bases in the two towers. The field \(D\) carries
the valuation and topology of the finite spectral extension of \(F\), and
the absolute value in each factor is residue-normalized.

## Proof

For \(A\subseteq K\) and \(a\) generating \(K/A\), write \(q_A(a)\) for
`normalizedMinpolyDerivative`, the derivative of the minimal polynomial
over \(A\) evaluated at \(a\) and divided by \(a^{[K:A]-1}\). In a finite
normal closure of \(K/F\), fix the inclusion \(\iota\) of \(K\). The image
of \(q_A(a)\) is a product of the factors
\(1-\tau(a)/\iota(a)\) over the other embeddings \(\tau\) that agree with
\(\iota\) on \(A\). Separability makes these factors nonzero.

The quotient \(q_F(\gamma)/q_E(\gamma)\) removes the factors for embeddings
that agree on \(E\). In the remaining product,
`norm_relativeRootDifference_of_howeFactorization` gives a factor of
spectral norm one when \(\tau\) and \(\iota\) disagree on \(\delta\). When
they agree on \(\delta\), it gives the norm of
\(1-\tau(y)/\iota(y)\). Agreement on \(\delta\) is agreement on \(D\).
Among embeddings agreeing on \(D\), agreement on \(E\) is equivalent to
agreement on \(ED\). The resulting product therefore has the spectral norm
of \(q_D(y)/q_{ED}(y)\).

`normalizedDerivative_norm_eq_of_howeFactorization` passes this equality
back to \(K\) by spectral norm compatibility in the tower. The spectral
valuation and the residue-normalized absolute value give the same
valuative relation. This yields equality of the residue-normalized absolute
values of the two norms to \(F\).

Apply `inductionTransferFactorOne_multiplicationMatrix` in each tower.
Norm transitivity and residue-normalized absolute value compatibility give
\(\lvert N_{K/F}(x)\rvert_F=\lvert N_{K/D}(x)\rvert_D\) for the quotient
\(x=q_D(y)/q_{ED}(y)\). Taking square roots gives the asserted equality.

## Sources

- J.-L. Waldspurger, *Sur les intégrales orbitales tordues pour les groupes
  linéaires: un lemme fondamental*, VII 1 (printed p. 886) for the factorization and VII 3 (i),
  equation (1) and the ensuing comparison (printed p. 888), for the
  positive factor. [DOI](https://doi.org/10.4153/CJM-1991-049-5)
- G. Henniart and R. Herb, *Automorphic induction for GL(n) (over local
  non-archimedean fields)*, §3.2 (printed pp. 139–140) for the
  residue-normalized positive transfer factor.
