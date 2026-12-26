# Two separating places in X.7.7

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.7.7, printed pp. 1238–1239, restricts the support in the
vanishing geometric expression (2) and rewrites the surviving terms
endoscopically. This module treats the calculation on a finite list
of transferred evaluations. It uses `FiniteEpsilon.Family` for the
finite part of a global twisted Levi and a tuple of actual local
auxiliary rows for each term.

Write \(c_{x,j}\) for the transferred constant term and \(d_{x,j}\)
for the transferred epsilon value at the row selected by \(x\) at \(j\).
They use X.3.5 (1), p. 1164, with the same rational component indices.
The sum considered here is
\[
 \sum_x\left(
 a_x\sum_i d_{x,i}(f_i)\prod_{j\ne i}c_{x,j}(f_j)
 + b_x\prod_j c_{x,j}(f_j)\right).
\]
`Expansion.term` uses the tensor evaluations before this factorization.
The scalar \(a_x\) includes the common coefficient and the other factors
for a finite distinguished place. The scalar \(b_x\) collects the
contributions with all finite factors constant terms. No choice of
normalization \(a_x=1\) is required.

`Separates` gives two alternatives for each competing term. The support
restrictions may already give zero constant terms at two distinct places.
Otherwise there are two distinct places with projected tests and
different Levi sharp characters. `Mismatch` uses the common lifts
of X.7.4, p. 1234, and identifies both local entries in one transfer
diagram. The projection used for the desired character forces the
competing constant term to vanish. The epsilon value at either place
can be arbitrary.

For the desired term \(x\) and place \(i\), if \(c_{x,i}(f_i)=0\),
the entire expression is
\[
 a_x d_{x,i}(f_i)\prod_{j\ne i}c_{x,j}(f_j).
\]
`reached` requires a vanishing sum of this form before isolation for
every allowed input at \(i\), with \(a_x\ne0\) and the other desired
constant terms nonzero. `Applicable` records the case of X.7.2, p. 1228,
with a representative supported on regular semisimple elements at a
finite place and with two distinct finite places of \(\tilde M\)-cuspidality.
At either of the latter places the constant term at any Levi containing
no conjugate of \(\tilde M\) must vanish. The local test spaces already
impose the exceptional restrictions.

The conclusion is (3) of X.7.7 for each reached row. Density for each
elliptic entry and `PadicKey.LocalCondition` give key hypothesis 1 with
the multiplier normalized to zero where the constant form vanishes.
This is a conditional reduction for the given family. It does not prove
the existence of these global tests, the trace formula identity (2),
the expansion over global pairs or density of the reached rows.
