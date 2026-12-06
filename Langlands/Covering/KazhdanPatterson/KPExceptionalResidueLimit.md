# Uniqueness of the continued Eisenstein series and the residue limit

`KPExceptionalResidueProperties` describes the continued Eisenstein series
\(E(\nu, f)\) only by two properties. Where \(\lambda + \operatorname{Re}\nu - \rho\)
lies in the open dominant chamber, that is, where consecutive coordinates of
\(\lambda + \operatorname{Re}\nu\) differ by more than \(1\)
(`IsKPEisensteinDominant`), \(E(\nu, f)\) is the Eisenstein series of the flat
family through \(f\). For every \(f\) and \(g\), the function
\(\nu \mapsto E(\nu, f)(g)\) is meromorphic on \(\mathbb C^r\) and
holomorphic on \(U\), one open dense set for all \(f\) and \(g\)
(`IsMeromorphicOn`). The residue of Kazhdan and Patterson (*Metaplectic
forms*, Publ. Math. IHÉS 59 (1984), §II.1, p. 113) is the limit
`IsKPExceptionalResidue` of
\[
  \Bigl(\prod_{i<j} \Lambda_{ij}\bigl(n(\nu_i-\nu_j)\bigr)\Bigr)^{-1} E(\nu, f)(g)
\]
as \(\nu \to 0\) through the points of \(U\) at which every \(\Lambda_{ij}\) is
holomorphic at \(n(\nu_i-\nu_j)\). This module proves the general facts used to
compute that limit. They use neither the cover's arithmetic nor the
exceptional condition, and hold for any family `Eis` and any set of sections
\(S\). The implication from a continuous extension at \(0\) to the residue
limit holds for arbitrary functions \(\Lambda_{ij}\). The nontriviality of the
limit filter, and hence the uniqueness of the limit, uses that every
\(\Lambda_{ij}\) is meromorphic on \(\mathbb C\): if some \(\Lambda_{ij}\)
is nowhere analytic, the set of points through which the limit is taken is
empty.

## The continued series is determined by its properties

- `isOpen_setOf_isKPEisensteinDominant`, `nonempty_setOf_isKPEisensteinDominant`:
  the set of \(\nu \in \mathbb C^r\) with \(\lambda + \operatorname{Re}\nu - \rho\)
  in the open dominant chamber is open, because it is a finite intersection of strict real
  inequalities. It is nonempty: \(\nu_i = -\lambda_i - 2i\) works, because then
  consecutive coordinates of \(\lambda + \operatorname{Re}\nu\) differ by
  \(2 > 1\).
- `kpContinuedEisenstein_eq`: suppose two families \(E_1\) and \(E_2\) are both
  the Eisenstein series of the flat family through \(f\) wherever
  \(\lambda + \operatorname{Re}\nu - \rho\) is in the open dominant chamber. Suppose also that
  \(\nu \mapsto E_k(\nu, f)(g)\) is meromorphic with domain of holomorphy
  \(U_k\) for \(k = 1, 2\). Then \(E_1(\nu, f)(g) = E_2(\nu, f)(g)\) for every
  \(\nu \in U_1 \cap U_2\). The flat family `flatBorelFamily` through \(f\)
  satisfies `IsFlatBorelFamily`
  (`isFlatBorelFamily_flatBorelFamily`), so the two families agree on this
  open set. The identity theorem `IsMeromorphicOn.eq_of_eqOn_isOpen` then
  gives equality on \(U_1 \cap U_2\).

## The residue limit

Write \(P(\nu) = \prod_{i<j} \Lambda_{ij}(n(\nu_i-\nu_j))\) and let \(T\) be the
set of \(\nu \in U\) at which every \(\Lambda_{ij}\), \(i<j\), is holomorphic at
\(n(\nu_i-\nu_j)\). Let \(C\) be a function such that, for \(\nu\) near \(0\),
\(C(\nu) = P(\nu)^{-1}\) whenever every such \(\Lambda_{ij}\) is holomorphic at
\(n(\nu_i-\nu_j)\). At an exceptional quasicharacter,
`IsKPAdelicExceptionalCharacter.exists_analyticAt_normalizingFactor` gives
such a \(C\), holomorphic at \(0\).

- `tendsto_kpExceptionalResidue_of_eventually_eq`: let \(H\) be continuous at
  \(0\) with \(C(\nu)\,E(\nu, f)(g) = H(\nu)\) for \(\nu \in U\) near \(0\).
  Then \(P(\nu)^{-1} E(\nu, f)(g) \to H(0)\) as \(\nu \to 0\) in \(T\). On \(T\)
  near \(0\), the normalized series equals \(H\).
- `isKPExceptionalResidue_of_eventually_eq`: let \(\theta\) be such that, for
  every \(f \in S\) and every \(g\), such an \(H\) exists with
  \(H(0) = \theta(f)(g)\). Then \(\theta\) is a residue
  (`IsKPExceptionalResidue`).
- `exists_isKPExceptionalResidue_of_eventually_eq`: if such an \(H\) exists for
  every \(f \in S\) and every \(g\), then a residue exists. It takes the value
  \(H(0)\) for a chosen \(H\).
- `neBot_nhdsWithin_kpExceptionalResidueDomain`: suppose \(n \neq 0\), \(U\) is
  dense and every \(\Lambda_{ij}\), \(i<j\), is meromorphic on \(\mathbb C\).
  Then \(0\) lies in the closure of \(T\), so the filter of the limit is
  nontrivial. Each \(\Lambda_{ij}\) is holomorphic on a punctured neighbourhood
  of \(0\) (`MeromorphicOn.eventually_analyticAt`). So near \(0\) every point
  with pairwise distinct coordinates lies in \(T\) if it lies in \(U\). Near
  \(0\), the points with pairwise distinct coordinates form an open set that
  contains \(z\,(0, 1, \dots, r-1)\) for small \(z \neq 0\). The dense set
  \(U\) meets this open set.
- `IsKPExceptionalResidue.eq_of_eventually_eq`: under the same assumptions, a
  residue \(\theta\) satisfies \(\theta(f)(g) = H(0)\) for every \(f \in S\) and
  every \(H\) as above. Limits along a nontrivial filter are unique. So under
  these assumptions the residue on \(S\) is unique.

For a completed L-function (`HeckeCharacter.IsCompletedLFunction`), the
meromorphy assumption on \(\Lambda_{ij}\) is the first part of the definition.
`IsMeromorphicOn` includes the density of \(U\).
