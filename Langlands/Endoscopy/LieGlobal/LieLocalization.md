# Rational images in adelic Lie and group orbits

Let \(G\) be an affine group scheme locally of finite type over a number
field \(k\). Write \(K=\bar k\), \(A=\mathbb A_k\) and \(B=K\otimes_k A\).
Fix \(X\in\mathfrak g(K)\) and \(t\in G(K)\). The hypothesis
`StableLiePair X t` has three parts.

* The adjoint stabilizer of \(X\) and centralizer of \(t\) coincide in \(G(K)\).
* The corresponding stabilizers after extension coincide in \(G(B)\).
* For each \(\sigma\in\operatorname{Gal}(K/k)\), one element of \(G(K)\)
  carries \((X,t)\) to \((\sigma X,\sigma t)\) by simultaneous conjugation.

For \(Y\in\mathfrak g(A)\), `CarriesToAdelicLie X Y g` means that
\(\operatorname{Ad}(g)X=Y\) over \(B\), with the two components included
from the two tensor factors. `InLieLocalization X Y` asks for a vector in
\(\mathfrak g(k)\) conjugate to \(X\) over \(K\) and to \(Y\) over \(A\).

Assume there is at least one such geometric adelic conjugator from \(X\)
to \(Y\). `LieLocalizationStatement` gives a unique \(y\in G(A)\) with
the following properties. The elements of \(G(B)\) carrying \(X\) to \(Y\)
are exactly those taking \(t\) to \(y\). The conjugacy class of \(y\)
belongs to the geometric fibre of the class of \(t\), and it is in the
image of `Stabilization.Elliptic.localize` precisely when
`InLieLocalization X Y` holds. This compares the two rational image tests
even if the geometric Lie orbit has no rational representative.

The statement is a derived step for the use of the group obstruction
calculation in Waldspurger, *Le lemme fondamental implique le transfert*
(1997), §10.9, p. 224. The two tests are related by simultaneous descent
over \(K\) and \(B\). No map from the whole Lie algebra to the group is
required.
