# Resultant order in a Howe factorization

Let \(K/F\) be a finite extension of \(p\)-adic fields, let \(E\) be an
intermediate field, and write \(m=[K:E]\). Suppose a nonzero generator
\(\gamma\) of \(K/F\) has the factorization \(\gamma=\delta y\), where \(y\)
is a principal unit and \(\delta^N\) lies in \(F\) for some \(N\) invertible
in \(\mathcal O_F\). Put \(D=F(\delta)\) and \(M=ED\). For a nonidentity
\(F\)-automorphism \(\sigma\) of \(E\), the theorem computes the normalized
order in \(E\) of the resultant of the characteristic polynomial of
multiplication by \(\gamma\) with its coefficient conjugate by \(\sigma\).

The scale term is \(m\,\operatorname{ord}_E N_{K/E}(\delta)\).
If \(\sigma\) extends to an \(F\)-automorphism \(\sigma'\) of \(M\) fixing
\(D\), the additional term is
\(\operatorname{ord}_E N_{K/E}(p_y^{\sigma'}(y))\), where \(p_y\) is the
minimal polynomial of \(y\) over \(M\). If \(\sigma\) moves an element of
\(E\cap D\), the order equals the scale term.

The proof uses the resultant-as-norm identity. A zero of the conjugate
minimal polynomial at \(\gamma\) would give an embedding from the power
basis of \(\gamma\) over \(E\) into an algebraic closure, extending the
coefficient automorphism and fixing \(\gamma\). Since \(\gamma\) generates
over \(F\), this embedding would agree with the inclusion, forcing
\(\sigma=1\). The spectral norm identity then also gives nonvanishing of
the residual evaluation in the extension case. To pass from spectral
norms to canonical orders, the proof compares residue-normalized absolute
values of the norms to \(F\), and then uses the relative norm order
identity to compare the orders of the norms to \(E\). Multiplicativity
of the norm and additivity of order on nonzero elements give the formula.

## Source

Waldspurger gives the conjugate-difference product and its valuation
decomposition in VII 3 (ii), equations (2)–(3) and the identification of
the remaining embeddings, printed pp. 888–889.
[Waldspurger (1991)](https://doi.org/10.4153/CJM-1991-049-5)
