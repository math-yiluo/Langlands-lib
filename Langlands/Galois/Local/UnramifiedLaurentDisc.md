# The completed unramified disc in equal characteristic

Let \(k\) be a finite field, \(K\) an algebraic closure of \(k\), and
\(F=k((X))\). Write \(R\) for the adic completion of the valuation ring
of the inertia fixed field in the separable closure of \(F\).

`UnramifiedLaurentDiscStatement` asserts that there is a ring isomorphism
\(e:K[[X]]\to R\) with the following properties.

* On \(k[[X]]\) it gives the usual inclusion through the valuation ring
  of \(F\). In particular the parameter is unchanged.
* It takes coefficientwise \(a\mapsto a^{|k|}\) to arithmetic Frobenius
  on \(R\). This action fixes the parameter.

Here \(K\) can be any algebraic closure in the same universe as \(k\).
No identification of \(K\) with the residue field of \(R\) is fixed in
advance. This internal comparison uses coordinates for a complete disc
with perfect residue field and the description of the residue action on
completed unramified integers. It relates the power series description of
geometric loops to the unramified completion used in the counting problem
of Ngô, *Le lemme fondamental pour les algèbres de Lie*, §8.2.
