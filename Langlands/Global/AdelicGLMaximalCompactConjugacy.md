# Maximal compact subgroups of adelic \(\mathrm{GL}_n\)

`compactConjugateIntoIntegral` proves that a compact subgroup \(H\) of
\(\mathrm{GL}_n(\mathbb A_{F,f})\) can be conjugated into
\(\prod_{v<\infty}\mathrm{GL}_n(\mathcal O_v)\). Its intersection with this
integral subgroup is open in \(H\), so the coset space is finite. Each coset
representative has integral projection at almost all finite places. Taking the
union of the finitely many exceptional sets shows that the whole of \(H\) has
integral projection outside a single finite set. At every remaining place,
`exists_conj_mem_localIntegral` gives a local conjugator. The local conjugators
at the integral places can be the identity, so the resulting tuple is a
finite adelic point.

`adelicGLMaximalCompactConjugacy` proves that every maximal compact subgroup
of \(\mathrm{GL}_n(\mathbb A_F)\) is adelically conjugate to
`standardCompactPoints`. The proof applies
`infiniteAdelicMaximalCompactConjugacy` to the infinite factor and
`compactConjugateIntoIntegral` to the finite projection. The paired conjugator
sends the original subgroup into the standard compact by
`mem_standardCompactPoints_iff`. Conjugation preserves maximal compactness,
so the inclusion is an equality.
