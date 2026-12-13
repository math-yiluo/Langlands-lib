# A CM field for an integral Weil number

`Langlands.AbelianVariety.WeilCMFieldStatement` gives an auxiliary CM number
field \(L\) for a Weil \(p^a\)-number \(\alpha\) with \(p\) prime and \(a>0\).
Under a specified embedding of \(L\) in \(\mathbb C\), some element maps to
\(\alpha\). For every prime \(w\) above \(p\), the residue degree
\(f_w=[\mathcal O_L/w:\mathbf F_p]\) is divisible by \(a\).

The local condition is motivated by the CM type construction in J. Tate,
*Classes d’isogénie des variétés abéliennes sur un corps fini*, Exposé 352,
§§3–4, pp. 100–104. For the additive valuation normalized by a uniformizer,
\([L_w:\mathbf Q_p]\operatorname{ord}_w(x)/\operatorname{ord}_w(p^a)\)
simplifies to \(f_w\operatorname{ord}_w(x)/a\) for nonzero \(x\), so the
condition ensures integrality of this count. This auxiliary assertion uses
an unrestricted field degree. Adjoining roots of unity of order
\(p^{3a}-1\) forces the residue degrees, and the conjugate absolute values
of the Weil number allow a common complex conjugation on the splitting field.
