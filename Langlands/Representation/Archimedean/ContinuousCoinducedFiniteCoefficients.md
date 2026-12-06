# Coefficients of compact-finite vectors in the induced Hilbert space

Let \(G\) be a locally compact, second-countable Hausdorff group with a
Haar measure \(\mu_G\) that is both left and right invariant, and let
\(G=PK\) with \(P\) a closed subgroup and \(K\) a compact subgroup. Let
\(\pi\) be a jointly continuous action of \(P\) on a finite-dimensional
complex inner product space \(V\) satisfying
\(\|\pi(p)v\|^2=\delta_P(p)\|v\|^2\), where \(\delta_P\) is the modular
character of \(P\). Fix a continuous, compactly supported, nonnegative
weight \(b\) on \(G\) normalized along the cosets \(Pg\):
\(\int_P b(pg)\,d\check\mu_P(p)=1\) for every \(g\), where the right Haar
measure \(\check\mu_P\) is the inverse of a left Haar measure \(\mu_P\). The weighted \(L^2\) form built from \(b\) and
\(\mu_G\) gives the Hilbert completion of the continuous sections of the
normalized coinduction, with the right-translation action
\(\beta\) of \(G\), which preserves the form, and dense injective equivariant embedding \(J\) of the
continuous sections.

Restriction to \(K\) identifies the continuous sections with the compact
picture, induced from \(P\cap K\) to \(K\). Composed with \(J\) it gives a
dense injective \(K\)-equivariant map into the Hilbert completion.
Finite-dimensionality of \(V\) gives admissibility of the compact section
space by evaluation at the identity. Compact averaging then lifts every
\(K\)-finite Hilbert vector to a continuous section
(`mem_range_coinducedHilbertEmbedding_of_isFiniteVector`).

The proposition `CoinducedHilbertFiniteCoefficientStatement`, which has
finite-dimensionality of \(V\) as an instance argument, says the
following. Let \(p\in[0,\infty]\) be an exponent for which the scalar spherical function
\(\Xi\) of the Iwasawa pair, built from \(\delta_P\), lies in
\(L^p(G,\mu_G)\). Then for every pair \(x,y\) of \(K\)-finite vectors of
the Hilbert completion, the coefficient \(g\mapsto\langle x,\beta(g)y\rangle\)
lies in \(L^p(G,\mu_G)\), for the same exponent and the same ambient
measure \(\mu_G\). Its proof `memLp_coinducedHilbertFiniteCoefficient`
writes \(x\) and \(y\) as images of continuous sections. The norm of their
coefficient is then bounded pointwise by a constant depending on the two
sections times \(\Xi\).

The modular squared-norm condition is essential: for \(G=P=\mathbb R\),
\(K\) trivial and \(\pi(t)z=e^tz\), every vector is \(K\)-finite and
\(\Xi=1\) lies in \(L^\infty\), but the coefficient \(e^t\) of a unit
vector is unbounded.
