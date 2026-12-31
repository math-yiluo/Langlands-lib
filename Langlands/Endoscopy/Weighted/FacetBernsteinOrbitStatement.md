# A level Hecke criterion for the Bernstein realization

`BernsteinOrbitStatement` isolates the representation-theoretic part of
`BernsteinRealizationStatement` in `FacetHeckeRealization`. Its purpose is to separate
the orbit calculation from the construction of a minimal parabolic. The Hecke
presentation, height algebra, ideal, spherical sum and coordinate form are those
of `FacetIwahoriHecke`.

Take a topological group \(G\) with its Borel measurable space and a Haar measure
\(dg\). Write \(K\) for a compact open level, \(P,U\) for subgroups, and \(A\)
for the real group algebra of the projected height flat. Assume the following.

* The spherical motions form a finite set. An \(A\)-algebra map into the level
  Hecke algebra takes every standard element with a specified lift to the
  corresponding double coset. The relation specifying lifts need not be a function.
* The function \(\chi:G\to A\) is right \(K\)-invariant, satisfies
  \(\chi(pg)=\chi(p)\chi(g)\) for \(p\in P\), and equals one on \(U\).
  Also \(K\subseteq U\) and \(P\cap U\subseteq K\).
* The chosen spherical lifts \(g_w\) belong to \(U\), give distinct double
  cosets and send the identity motion to one. The cells \(P g_w^{-1} K\)
  cover \(G\).
* Each dominant translation by \(l\) has a lift \(a\in P\) on which \(\chi\)
  is the monomial of the projected height of \(l\). For \(u\in U\) with
  \(ua\in PK\), both \(u\) and \(a^{-1}ua\) belong to \(K\).
* The classes of the spherical standard elements span the quotient by the
  Bernstein left ideal over \(A\).

The conclusion gives an \(A\)-linear map \(\Psi\) from the presented Hecke algebra
to functions on \(G\). Its kernel is the Bernstein ideal. Its image consists of
all right \(K\)-invariant functions satisfying \(f(pg)=\chi(p)f(g)\) for \(p\in P\).
For every lift, left multiplication by its standard element acts on each
coefficient by integrated right translation over the double coset, divided
by the volume of \(K\). The unit maps to a function supported in \(PK\) with
value one at the identity, and the spherical sum maps to \(\chi\). The spherical
expansion in the quotient is unique and evaluation at one gives the Bernstein
coordinate form.

The hypotheses are chosen so that the function equal to \(\chi\) on \(PK\)
and zero elsewhere can serve as the cyclic vector. The translation condition
selects the contributing right coset for this vector on \(U\), and the
spherical lifts supply the points at which to test coefficients. This explains
why spanning is an input while independence is a conclusion.
