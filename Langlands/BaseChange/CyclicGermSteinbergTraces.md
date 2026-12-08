# Germ coefficient pairings for the induced Steinberg traces

`cyclicGermSteinbergTraces` chooses a nonzero twist intertwiner for
each admissible induced centered Steinberg product indexed by a
partition \(\beta\) of \(s\), ordered by increasing parts. The
intertwiners are independent of the test shape and rotation exponent.

The theorem takes a \(p\)-adic field with its Borel measurable
structure, a uniformizer \(\pi\) of order \(1\), and its residue
cardinality \(q\). The multiplicative character \(\kappa\) is
continuous and trivial on units of valuation \(1\). Its value on
\(\pi\) is a primitive \(r\)-th root of unity. The ranks satisfy
\(N=e r s=m+1\) with \(r,e>0\). The additive Haar measure gives the
integers volume \(1\), and the group Haar measure gives the standard
maximal compact subgroup volume \(1\).

For each integer \(k\) coprime to \(e\), use the volume-normalized
rotation test with shape \((r\alpha)^e\) and exponent \(krs\), where
\(\alpha\) runs through ordered shapes of \(s\). The sum of the twisted
traces weighted by a complex coefficient family \(g\) equals
\((-1)^{Nk-ks}\) times `howeGermShapePairing g α`. The family of
these sums over all \(\alpha\) determines \(g\).

The proof applies `cyclicSteinbergRotationTrace` for each \(\beta\)
and collects its choices of intertwiners. The binary table counts
equal the monomial coefficient counts by
`card_binaryTables_eq_incidenceCount`, so the trace sum factors
as the common sign times the shape pairing. The sign is nonzero,
which gives injectivity by `cyclicGermTraceSeparation`.
[Waldspurger, *Sur les intégrales orbitales tordues pour les groupes
linéaires. Un lemme fondamental*, V.11, pp. 877–878 and VII.2, p. 887](https://doi.org/10.4153/CJM-1991-049-5)
