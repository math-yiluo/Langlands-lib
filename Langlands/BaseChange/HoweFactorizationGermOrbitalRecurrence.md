# The rotation tests at a tame Howe factorization

Let \(K/F\) be a finite extension of \(p\)-adic fields with
\([K:F]<p\), and let \(E/F\) be an unramified Galois subextension.
Take a continuous character \(\kappa\) of \(F^\times\) with kernel
\(N_{E/F}(E^\times)\), a nonzero \(\delta\) minimal over \(F\) in
\(D=F(\delta)\), and a principal unit \(y\in 1+\mathfrak p_K\).
Put \(M=ED\), \(e=e(D/F)\), \(f=f(D/F)\), \(r=[E:F]\),
\(m=[K:E]\), \(r'=[M:D]\), and \(m'=[K:M]\).
The lower weight is \(\kappa'=\kappa\circ N_{D/F}\) and has kernel
\(N_{M/D}(M^\times)\).

The theorem chooses integral \(F\)-coordinates for \(K\), related
to any other integral coordinates by an element of the standard
maximal compact subgroup. It uses multiplication by \(\delta y\)
in those coordinates and multiplication by \(y\) in the \(D\)-basis
formed from integral bases of \(M/D\) and \(K/M\). The orbital
comparison assumes that the upper representative is regular
semisimple and that \(\kappa\circ\det\) is trivial on its centralizer.
The ambient Haar measures give volume one to the two standard
maximal compact subgroups. The centralizer measures have equal
pushforwards in the upper group through the commutant identification,
and each quotient measure is compatible with the corresponding
ambient and centralizer measures.

The determinant order \(a\) over \(E\) and the order \(d\) of \(\delta\)
in \(D\) satisfy \(ea=md\). The rank identity converts the fixed
rotation exponent \(ra\) into \(d\,r(m/e)\). Minimality of \(\delta\)
gives coprimality of \(e\) and \(d\). The residue factor
\(f'=f/\gcd(r,f)\) is positive and satisfies \(f'm'=m/e\). For a
shape \(\alpha\) of \(m/e\), the upper test has parahoric shape
\((r\alpha)^e\), formed by repeating \(r\alpha\) exactly \(e\) times,
and rotation exponent \(d\,r(m/e)\). Its orbital value vanishes
when some part of \(\alpha\) is indivisible by \(f'\). Otherwise
it equals the lower orbital value at rotation exponent zero and
shape \(r'(\alpha/f')\), with the divided parts in the same order.
The proof uses `howeGermOrbitalTests` to identify the mass-one
orbital tests with the index-normalized rotation functions.

These are the orbital comparisons of VI.4 in the forms used for the
compact germ recurrence of VII.2. [Waldspurger, *Sur les intégrales orbitales tordues pour les groupes linéaires*](https://doi.org/10.4153/CJM-1991-049-5)
