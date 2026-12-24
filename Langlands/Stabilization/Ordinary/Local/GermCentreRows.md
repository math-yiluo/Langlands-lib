# Recovering singular evaluations from ambient regular rows

In *A stable trace formula III*, §3, pp. 30–31 and 33, Arthur uses the
diagonal Shalika germs to extract the coefficients of an expansion on the
regular locus. `GermCentreRowsStatement` isolates the ordinary linear
argument for (3.3)–(3.4) in the nonarchimedean source spaces of simultaneous
transfer.

Fix a source Levi \(M\) in \(X\) and a germ centre \(D\) in \(M\). Assume an
invariant clopen cut \(U\) selects, inside the fibre over the stable
parameter \(D.c\), exactly the points whose semisimple part belongs to
\(O\). Write \(H\) for approach to the parameter through regular indices of
\(M\), \(K\) for its restriction to \(U\), and \(R\) for the further
restriction to the ambient regular locus. The statement includes detection
on \(K\) by that locus and finite dimensionality of
\(B=\mathrm{sourceOver}(M,O)\).

For any ordinary Shalika representative \(g\) on \(H\), a subspace of
distributions contains \(B\) exactly when it eventually contains
\(g(\mathrm{eval}_i)\) on \(R\). For every finite basis of \(B\),
`RowDiagonalLaw` gives linear interpolation by tests, recovery of the
coefficients by evaluation and independence of the coefficient germs.
Equivalently at the level of individual linear conditions, for a quotient
test \(f\) and a linear functional \(c\) on distributions,
\[
  \mathrm{eval}_i(f)=c(g(\mathrm{eval}_i))\quad\text{eventually on }R
  \quad\Longleftrightarrow\quad
  \delta(f)=c(\delta)\quad(\delta\in B).
\]
The finite germ quotient at the full centre is part of \(D\). The choice
of cut and any weighted identity to which recovery is applied are separate
geometric inputs.
