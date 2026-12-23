# A Casimir bound at fixed imaginary size

Let \(H\) be a split Cartan of a finite-dimensional complex Lie algebra.
For a `CartanCasimir` let \(Q\) denote the inverse quadratic form on
\(H^*\). `CartanCasimir.Nonnegative` means that \(Q\) takes real,
nonnegative values on covectors whose coordinates in the dual of the
specified basis \(b\) are real.

`CartanCasimir.lower_bound` derives a uniform lower bound for
\(\operatorname{Re}\chi(\Omega)\) from `CartanCasimir.value`. It applies
to all central characters with Harish-Chandra parameter \(\Lambda\)
for which the imaginary coordinates have fixed `parameterSize` \(t\).
The real linear change of coordinates \(S\) defining that size may be
chosen independently of \(Q\).

Write \(\Lambda=g+ih\) with \(g,h\) real in the dual basis.
Reality of \(Q(g+h),Q(g),Q(h)\) makes the mixed term in \(Q(g+ih)\)
purely imaginary. Thus \(\operatorname{Re} Q(\Lambda)=Q(g)-Q(h)\)
and the first term is nonnegative. If \(x\) lists the coordinates of
\(h\), the size condition bounds each coordinate of \(Sx\) by \(|t|\).
The closed ball of this radius in the supremum norm is compact.
The finite-sum expression for \(Q\) gives continuity in coordinates,
so its real part after the change by \(S^{-1}\) has an upper bound
\(M\) there. Choosing one weight basis and one real regular chamber
element for all characters gives the bound
\(-M-\operatorname{Re} Q(\rho)\) by the shifted Casimir formula.
