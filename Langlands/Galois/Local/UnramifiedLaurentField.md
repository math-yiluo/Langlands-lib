# Laurent coordinates on the completed maximal unramified field

Fix a finite field \(k\) and an algebraic closure \(K\) in the same
universe. Let \(F=k((X))\) and let \(L\) be the normed completion of the
maximal unramified extension of \(F\) inside a separable closure.

`UnramifiedLaurentFieldStatement` asserts the existence of an
\(F\)-algebra isomorphism \(e:L\to K((X))\), for the coefficientwise
inclusion of \(F\), taking the valuation ring onto the valuation ring.
For every \(z\in L\) and \(n\in\mathbb Z\) the coefficient of \(X^n\)
in \(e(\varphi z)\) is the \(|k|\)-th power of the coefficient in \(e(z)\),
where \(\varphi\) is completed arithmetic Frobenius. The analogous formula
for \(\varphi^{-1}\) uses geometric Frobenius on \(K\).

This is the fraction field version of the comparison on completed
unramified integers. It supplies the change of valued fields used to
compare integral model quotients with Laurent series loops in the
local counting problem of Ngô, *Le lemme fondamental pour les algèbres
de Lie*, §8.2.
