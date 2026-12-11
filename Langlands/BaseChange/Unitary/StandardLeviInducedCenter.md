# Standard Levis of groups with induced centre

This file states the proposition
`Langlands.BaseChange.Unitary.PrincipalSeries.StandardLeviInducedCenter`
and does not prove it.

## Statement

Let `M : RationalBorelModel k B` be a rational Borel model of an unramified connected reductive
group \(G\) over the nonarchimedean local field \(k\) (see
[SimilitudeUnitaryIrreducibility](SimilitudeUnitaryIrreducibility.md)). If `M` has induced
centre, then every rational Borel model `ML : RationalBorelModel k BL` of a standard Levi
subgroup (`IsStandardLeviModel M ML`: a rational Levi subgroup of a parabolic subgroup
containing the chosen Borel subgroup, with the same maximal torus) also has induced centre.

## Mathematical origin

This is a derived statement; it is the structural fact behind the clause of the induced-centre
irreducibility theorem that concerns standard Levi subgroups. Let \(T\) be the maximal torus,
\(\Delta\) the simple roots of \(G\) with respect to the Borel subgroup, and \(\Delta_L\subset\Delta\)
the simple roots of the standard Levi \(L\). Since \(G\) is quasi-split, the Galois action on
\(X^*(T)\) permutes \(\Delta\), and \(\Delta_L\) is Galois-stable because \(L\) is defined over
\(k\). The centres are \(Z_G=\bigcap_{\alpha\in\Delta}\ker\alpha\) and
\(Z_L=\bigcap_{\alpha\in\Delta_L}\ker\alpha\), so restriction of characters gives an exact
sequence of Galois modules
\[
0\to \mathbb Z[\Delta\setminus\Delta_L]\to X^*(Z_L)\to X^*(Z_G)\to 0,
\]
where \(X^*(Z_L)=X^*(T)/\mathbb Z\Delta_L\) and \(X^*(Z_G)=X^*(T)/\mathbb Z\Delta\). The outer
terms are torsion-free, so \(Z_L\) is a torus. Both outer terms are permutation modules (the
right one because \(Z_G\) is induced), and extensions of permutation modules of a finite group by
permutation modules split, since \(H^1(H,\mathbb Z[\Gamma/H'])=0\) for subgroups \(H,H'\) by
Mackey's formula and \(\operatorname{Hom}(H,\mathbb Z)=0\). Hence \(X^*(Z_L)\) is a permutation
module and \(Z_L\) is an induced torus.
