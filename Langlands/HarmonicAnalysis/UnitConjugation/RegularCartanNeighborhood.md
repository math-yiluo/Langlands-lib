# Regular Cartan neighborhoods

For a regular element \(X\) of a finite-dimensional semisimple algebra
in characteristic zero, `RegularCartanNeighborhoodStatement` gives
a basis of its centralizer \(C\) made of elements \(zX^n\) with central
\(z\). A regular point \(Y\) of \(C\) has the same algebra centralizer,
unit stabilizer and ellipticity as \(X\).

The central-power spanning theorem permits a basis chosen from those
powers. For the centralizer comparison, two commuting regular elements
have commutative centralizers. Each centralizer contains the other point,
so commutativity gives both inclusions. The equal algebra centralizers
have the same commuting units and impose the same idempotent condition
for ellipticity.

`isOpen_regularSet` gives openness for the module topology over a
Hausdorff topological field. The distinguished coefficient of the
adjoint characteristic polynomial is the evaluation of the associated
generic coefficient polynomial in continuous basis coordinates. Thus a
neighborhood of \(X\) in its centralizer consists of regular points, and
the centralizer and ellipticity comparison holds throughout that
neighborhood.

Harish-Chandra uses such centralizer neighborhoods in *Admissible
invariant distributions on reductive \(p\)-adic groups*, §1.1,
Corollary 1.3, printed p. 6, and §1.6, Lemma 1.19, printed p. 12.
