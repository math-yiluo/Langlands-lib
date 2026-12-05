# Parity of the scale term in a Howe factorization

Let \(K/F\) be a finite extension of \(p\)-adic fields, let \(E/F\) be an
unramified subextension, and let \(D\) be any intermediate field. Write
\(m=[K:E]\) and let \(v_L\) be the normalized integer order of a local field
\(L\), extended by \(v_L(0)=0\) in Lean. The theorem
`howeFactorizationResultantScaleParity` proves

\[
m\,v_E(N_{K/E}(z)) \equiv m\,v_D(z) \pmod 2 \qquad (z\in D).
\]

For \(D=F(\delta)\) and \(z=\delta\), Waldspurger expresses the scale
contribution using the order in a Galois closure. The norm-order and
restriction formulas identify that contribution with
\(m\,v_E(N_{K/E}(\delta))\). [Waldspurger (1991), §VII.3(ii), equation (4), p. 888](https://doi.org/10.4153/CJM-1991-049-5).

The proof combines the norm-order formula, the restriction formula for
normalized orders, and degree multiplicativity. Writing \(e_L\) for the
absolute ramification index, this gives
\(e_Dv_E(N_{K/E}(z))=e_Emv_D(z)\). For uniformizers \(\pi_D\) and \(\pi_F\)
set \(s=v_E(N_{K/E}(\pi_D))\) and \(a=v_D(\pi_F)\). The same formulas give
\(e_Ds=e_Em\) and \(e_Fa=e_D\). Since \(E/F\) is unramified, \(e_F=e_E\)
and hence \(as=m\). Substituting \(e_Ds=e_Em\) into the formula for \(z\)
gives \(v_E(N_{K/E}(z))=s v_D(z)\). The congruence follows by multiplying
\(s^2\equiv s\pmod 2\) by \(a v_D(z)\).
