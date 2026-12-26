# Simultaneous values of transferred constant terms

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.7.7, printed pp. 1238–1239, impose values on several
transfers at the same separating place. A similar restriction of
support occurs on p. 1240 after (1). `PadicTable.Statement` gives a
local criterion for this choice at a finite place when the list of
rows is fixed. It allows different rows to have common rational
matches or matches conjugate in the ambient group.

For a fixed Levi let \(j\) label a matching datum and an auxiliary
point \(\delta_{1j}\). Write \(R_j\) for the consistent rational
representatives of its norm fibre. Each \(r\in R_j\) is required to
be strongly regular in the ambient group as well. Write \(a(r)\)
for its image in the ambient twisted chart. The columns are the
finite union of these images. For values \(z\) on the columns form
\[
  b_j=\sum_{r\in R_j}
     \Delta_j(\delta_{1j},r)\,[M_r(F):M_r^0(F)]^{-1} z(a(r)).
\]
Here `NormData.extend` gives the transfer factor, and `M.D.index`
is the full to neutral centralizer index. This is the `auxiliaryValue`
normalization of X.3.5, p. 1164, without a further twist root.
The constant term uses the compatible measures of `SourceLevi` and
the descent laws in the statement.

Let \(U\) be an invariant open set disjoint from the preimage of
the exceptional parameters of `Twisted.exceptional`. The columns
outside \(U\) must have value zero. For every rational twisted
conjugacy \(q=g^{-1}p\theta(g)\) between columns require
\(z(q)=\omega(g)^{-1}z(p)\). This includes stabilizer relations.
Although the function \(z\) is defined on all strongly regular
points, only its values on the columns enter the equations.

With coherent source measures these equations have a solution
exactly when the values \(b_j\) can be obtained from the constant
term of one Schwartz–Bruhat test supported in \(U\) and satisfying
the exceptional restriction. The test has zero constant term on
every Levi whose ambient-regular points miss \(U\). Thus a choice
of \(U\) avoiding such points for every Levi containing no conjugate
of the given one gives the relative cuspidality condition of X.7.2,
p. 1228. Existence of that open set and solubility for a particular
list of prescribed zeros and ones are separate geometric questions.
