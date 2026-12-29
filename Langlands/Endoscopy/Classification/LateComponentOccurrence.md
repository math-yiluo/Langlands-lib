# A full local label above a connected occurrence

`LateComponentOccurrenceStatement` is an internal finite-index representation
lemma motivated by the passage to full orthogonal groups in Arthur, *The
Endoscopic Classification of Representations*, §7.4. It separates the
realization of a label from the comparison of distributions.

Write \(G=L.X\) and \(H=L.\mathrm{identity}\). The local group is second
countable and \(H\) is open, normal and of finite index. Suppose an
irreducible admissible representation \(\sigma\) of \(H\) is embedded by
\(i\) into an \(H\)-representation \(\rho\) carrying an invariant positive
Hermitian form. The carrier of \(\rho\) may be larger than the universe
used for labels. There is a `ComponentOccurrence`, consisting of

* an irreducible admissible label \(\pi\) of \(G\),
* a projection \(q:\pi|_H\to\sigma\) and section \(s\) with \(qs=1\),
* injectivity of the coinduced intertwiner
  \(v\mapsto(g\mapsto i(q(\pi(g)v)))\).

`ComponentOccurrence.toDiscreteTerm` takes this intertwiner as the actual
inclusion into \(\mathrm{Coind}_H^G\rho\), with the finite coset sum of
the given form. Thus one can retain the ambient representation when
passing from an occurrence on the connected group to a full local term.
For an automorphic application the ambient action and the embedding on
\(H\) must be provided separately. The statement makes no assertion of
uniqueness of the full label or of a character normalization.
