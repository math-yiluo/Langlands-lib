# Ordinary compact germ recurrence for a tame Howe factorization

Let \(K/F\) be a finite extension of \(p\)-adic fields with \([K:F]<p\), and
let \(\delta y\) generate \(K/F\), where \(y\) is a principal unit. Put
\(D=F(\delta)\) and assume that \(\delta\) is minimal over \(F\). Write \(e\)
and \(f\) for the ramification index and residue degree of \(D/F\), let
\(d=\operatorname{ord}_D\delta\), and set \(s=[K:F]/e\).

`howeFactorizationOrdinaryCompactGermRecurrence` chooses integral upper
coordinates for multiplication by \(\delta y\). For any integral basis over
\(\bot\sqcup D\), restriction of the multiplication matrix of \(y\) along the
degree-one extension \((\bot\sqcup D)/D\) gives a regular elliptic lower
matrix. The measure hypotheses use additive Haar measures giving the rings of
integers volume one, group Haar measures giving the standard maximal compact
subgroups volume one, and compatible quotient measures. The two centralizer
Haar measures have equal pushforwards through the commutant embedding.

The upper and lower compact germ expansions have rank-one twisting degree and
trivial character. With upper slope \(d/e\) and scaling scalar of order
\(-d\), and lower slope zero and scaling scalar one, their germ polynomials
\(P\) and \(P'\) satisfy
\[
  (-1)^{[K:F]d-ds}P(X_1,\ldots,X_N)
    =P'(X_1^f,\ldots,X_N^f)
\]
for every finite \(N\).

The proof applies `howeFactorizationCompactGermRecurrence` to the bottom
intermediate field and the trivial character. It takes the degree-one integral
restriction basis from `howeFactorizationTrivialExtension`. The bottom
extension and the lower compositum extension both have degree one, so equality
of the degree indices transports the two expansions. Substitution of
\(\gcd(1,f)=1\) gives the displayed Adams substitution. This is the ordinary
specialization of Waldspurger VII.2 used in VIII.1(i).
[Waldspurger (1991), *Sur les intégrales orbitales tordues pour les groupes linéaires : un lemme fondamental*](https://doi.org/10.4153/CJM-1991-049-5)
