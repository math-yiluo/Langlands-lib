# Changing the base point of the two fibres

`FibreReindex.Statement` makes explicit the change of representative
in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.3.2, pp. 1152–1153. The definitions there use a point
\(\gamma\) to index both \(X(\gamma)\) and \(X^{\mathcal E}(\gamma)\).
The calculation on p. 1153 first takes the stable class of \(\gamma\)
and then distributes a sum among its rational classes.

Fix an affine group scheme over a field, a twisting automorphism
and `EllipticCharts` for the given elliptic data. Let \(g,h\) be
strongly regular points that are geometrically conjugate. Then

* there is a unique equivalence \(X(g)\simeq X(h)\) carrying the
  rational class of each point to the rational class of that same
  point, and \(k(g)=k(h)\),
* there is a unique equivalence
  \(X^{\mathcal E}(g)\simeq X^{\mathcal E}(h)\) preserving the datum
  and sending the outer orbit represented by each matching regular
  point to the orbit represented by the very same point,
* for each datum the outer action is free over \(g\) if and only
  if it is free over \(h\), in the sense of `OuterCharts.Free`.

The assertion uses the stable relation and the norm relation of the
specified charts. It requires neither finiteness of the fibres nor
freeness of the outer action. In particular, the equality of `Nat.card`
values applies before one proves finiteness. It does not identify the
rational component indices of the two centralizers.
