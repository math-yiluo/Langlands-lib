# Regular expansions from regular agreement of the relative series

`EisensteinPartsRegularExpansionFromRegularAgreementStatement` takes the inducing
family, coefficient expansions and Bruhat data of
`EisensteinPartsRegularExpansionStatement`. For each \(P_S \subseteq Q\), label
and coefficient index, the supplied relative function must agree with the
summable relative Eisenstein series in every nested presentation above an
intrinsic regularity threshold. This is the relative-series hypothesis of
`EisensteinPartsBruhatIdentificationStatement`. The meromorphy hypotheses on
the original family and on the coefficients are as in
`EisensteinPartsRegularExpansionStatement`.
[Regular expansion statement](AdelicEisensteinConstantTermPartsPremises.md) ·
[Bruhat identification statement](AdelicEisensteinPartsBruhatIdentificationStatement.md)

For \(R \subseteq Q\), both \(R\)-constant terms have finite polynomial-orbit
expansions with a common regularity threshold and a common degree bound. The
labels are indexed by a Bruhat cell \(s\) along \(R\), an inducing form and a
normalized exponent \(\mu\) with nonzero component in its constant term along
the cell's source. The label is \([s(\mu+\lambda)]_R+\rho_R\). The expansion of
the main part uses cells with \(sM_Ps^{-1}\subseteq M_Q\). The remainder uses
the complementary cells.

The proof applies `eisensteinPartsBruhatIdentification` directly to regular
agreement and summability. This gives the two filtered Bruhat sums at \(Q\).
`bruhatSummandConstantTermFibre` and `constantTerm_sum_fibres` take their
constant terms along \(R\), regrouping by the projection \(\iota_{Q,R}\).
The full-source criterion on the projected cell gives the two filters along
\(R\).
[Bruhat identification](AdelicEisensteinPartsBruhatIdentification.md) ·
[Fibre formula](AdelicBruhatSummandConstantTermFibreProof.md)

For each retained cell and inducing form, `constantTermAutomorphy` and
`exists_nonzero_isAutomorphicExponentDecomposition` supply a finite
decomposition of the inducing constant term. `summand_exponentExpansion`
turns these components into terms with polynomial orbits. The proof takes
the finite supremum of the source degree bounds and uses a common threshold
for Bruhat identification, the fibre formula and the Bruhat expansion
along \(R\). It enumerates the filtered cell, form and exponent indices
before choosing \(\lambda\).
[Summand expansions](AdelicBruhatSummandExponentExpansion.md)

The Bruhat sums and the label formula are from E. Lapid, *On Arthur's
asymptotic inner product formula of truncated Eisenstein series*, Clay Math.
Proc. 13 (2011), §6, Proposition 4 and (12)–(13), printed pp. 321–322.
