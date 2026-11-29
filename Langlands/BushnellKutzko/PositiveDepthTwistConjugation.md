# Conjugation of a trace-twisted simple character at positive depth

`PositiveDepthTwistConjugationStatement` is the mixed-lattice form of BK93 (8.1.12) for
\(\vartheta=\theta\psi_c\) on \(H^m(\beta,\mathfrak A)\), where \(m\ge1\),
\(\theta\in C(\mathfrak A,m-1,\beta)\) and \(c\in\mathfrak P^{-m}\).
In the nonscalar case write \(r=-k_0(\beta,\mathfrak A)\). The mixed adjoint
lattice consists of \(x\in\mathfrak P^{r-m}\) with
\(a_\beta(x)\in\mathfrak P^{-m}\), where \(a_\beta(x)=\beta x-x\beta\).
It contains the product lattice \(\mathfrak Q^{r-m}\mathfrak N_{-r}\)
used in (8.1.12). An element \(q\in\mathfrak Q^{r-m}\) commutes with
\(\beta\), so \(a_\beta(qz)=q\,a_\beta(z)\in\mathfrak P^{-m}\) for
\(z\in\mathfrak N_{-r}\).
The unit \(u=1+x\) normalizes \(H^m(\beta,\mathfrak A)\), and
\(\vartheta(ugu^{-1})=(\theta\psi_{c+a_\beta(x)})(g)\) on that group.
For a scalar \(\beta\), the statement uses the stratum level as a finite
cutoff and the adjoint vanishes.

`positiveDepthTwistConjugation` constructs \(u\) in \(U^{r-m}(\mathfrak A)\).
In the nonscalar case, forward restriction to index
\(\max(m-1,\lfloor r/2\rfloor)\) supplies the character used in
`simpleCharacterCommutatorAt`. The mixed conjugation formula at \(t=m\)
gives normalization of \(H^m\) and the trace factor with coefficient
\(u^{-1}\beta u-\beta=u^{-1}a_\beta(x)\). For scalar \(\beta\) the
scalar normalizer formula gives normalization and invariance of \(\theta\).

The difference between \(u^{-1}a_\beta(x)\) and \(a_\beta(x)\) belongs to
\(\mathfrak P^{1-m}\) since \(r>m\). The conductor condition kills its
trace character on \(U^m\). The complementary-depth conjugation formula
also fixes the values of \(\psi_c\) there. These identities combine to
give the new twist on the original character group.

C. J. Bushnell and P. C. Kutzko, *The admissible dual of GL(N)
via compact open subgroups*, Annals of Mathematics Studies 129, 1993,
(1.4.3) and (8.1.12), printed pp. 36 and 272 (PDF pp. 48 and 284),
`bushnell-kutzko-1993-admissible-dual-gln`.
