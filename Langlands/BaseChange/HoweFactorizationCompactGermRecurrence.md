# The compact germ recurrence for a tame Howe factorization

Let \(K/F\) be a finite extension of \(p\)-adic fields with
\([K:F]<p\), and let \(E/F\) be an unramified Galois subextension.
Write a generator of \(K/F\) as \(\delta y\), where \(y\) is a
principal unit and \(\delta\) is minimal over \(F\) in \(D=F(\delta)\).
Put \(M=ED\), \(r=[E:F]\), \(m=[K:E]\), \(m'=[K:M]\),
\(e=e(D/F)\), \(s=m/e\), \(d=\operatorname{ord}_D\delta\), and
\(f'=f(D/F)/\gcd(r,f(D/F))\). The upper integral coordinates are
chosen by the orbital descent. Their change of basis from any given
integral coordinates lies in the standard maximal compact subgroup.
In these coordinates \(\gamma\) is multiplication by \(\delta y\).
The lower representative \(z_0\) is multiplication by \(y\) in the
restriction basis from integral bases of \(M/D\) and \(K/M\), at
rank \([K:D]=m'[M:D]\).

Use the norm-kernel character \(\kappa\) of \(F^\times\) and its
lower character \(\kappa'=\kappa\circ N_{D/F}\). The orbital
comparison assumes regular semisimplicity of \(\gamma\) and
triviality of \(\kappa\circ\det\) on its centralizer. The additive
Haar measures give volume one to the integer rings and the group
Haar measures give volume one to the standard maximal compact
subgroups. The centralizer Haar measures have equal pushforwards
through the commutant identification and the orbital quotient
measures are compatible.

The compact expansions at \(\gamma\) and \(z_0\) give coefficient
families indexed by partitions of \(s\) and \(m'\), respectively,
with the signed rotation trace normalization of
`IsCyclicCompactGermExpansion`. For their germ polynomials \(P\)
and \(P'\), the identity is
\[
  (-1)^{[K:F]d-ds}P(X_1,\ldots,X_N)
    = P'(X_1^{f'},\ldots,X_N^{f'})
\]
for every finite number of variables \(N\).

The proof uses the fixed integral coordinates and compare-or-vanish
rotation test values of `howeFactorizationGermOrbitalRecurrence`.
The lower matrix is regular elliptic since \(D(y)=K\).
The compact slope calculation gives slopes \(d/e\) and \(0/1\),
with scalar of order \(-d\) upstairs and scalar one downstairs.
The lower extension is unramified Galois, with the norm-kernel
character supplied by orbital descent. Applying
`cyclicCompactGermAtRank` to each representative supplies the
compact expansions. The two signed trace pairings and the
orbital rotation recurrence then give the polynomial identity
through `cyclicGermRotationRecurrence`.

The coordinates and identity are those of Waldspurger VII.1–2
(pp. 886–887).
[Waldspurger, *Sur les intégrales orbitales tordues pour les groupes linéaires*](https://doi.org/10.4153/CJM-1991-049-5)
