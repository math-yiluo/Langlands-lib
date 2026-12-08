# Transposition through invariant Hermitian pairings

Let \(T:V'\to W'\) be a linear map intertwining the compact and real infinitesimal
actions. Invariant sesquilinear forms \(Q_V:V\times V'\to\mathbb C\) and
\(Q_W:W\times W'\to\mathbb C\) induce its transpose by
\(Q_V(Sw,v')=Q_W(w,Tv')\). The forms are conjugate-linear in their first argument.
Assume the form on \(V\times V'\) separates both sides.
The compact action on \(V'\) is admissible and has continuous coefficients.
Every vector of \(V,V',W\) is compact-finite.

The compact invariance of \(Q_V\) identifies its first-argument map with an equivariant
conjugate-linear map into the algebraic dual of \(V'\). Its range consists of compact-finite
functionals because the source vectors are compact-finite. Admissibility and continuity give
finite-dimensional isotypic components, so `KFiniteDual.mem_of_separating` shows that the
range contains every compact-finite functional. In particular it contains \(Q_W(w,T-)\).
The proof composes this conjugate-linear assignment with the conjugate-linear inverse of
the first-argument map of \(Q_V\) onto its range.

Compact equivariance follows from the dual action on the functionals. Infinitesimal skewness and
intertwining by \(T\) give equivariance of \(S\) for the real infinitesimal actions, and
tensor induction extends it to their complexification.

If \(T\) is surjective and \(Q_W\) separates \(W\), the pairing identity gives injectivity
of \(S\).

This is the sesquilinear version of the finite-dual construction in
`ComplexStandardHomTransposeProof`. It gives the algebraic transposition used in the
Hermitian form of the dualization in Mœglin–Waldspurger,
*Le spectre résiduel de GL(n)*, Annales scientifiques de l'École Normale Supérieure 22
(1989), 605–674, §I.9, p. 638.
