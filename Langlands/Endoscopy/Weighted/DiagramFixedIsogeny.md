# The fixed-to-quotient isogeny and its Lie inverse

In Waldspurger, *A propos du lemme fondamental pondéré tordu*, §5.3,
p. 151, the arrow from the neutral fixed torus through the quotient
to the endoscopic torus occurs in the chain whose rational inverse
defines \(j_*\). This file states the part of that calculation over the
ground field when the quotient map is rational, as in the conjugated
map (2) of *L’endoscopie tordue n’est pas si tordue*, 2006 manuscript
§5.9(ii), p. 70.

Let \(F\) have characteristic zero and let \(T,U,W\) be tori over \(F\).
Suppose \(\alpha\) is an automorphism of \(T\) of positive period \(n\),
\(w:W\to T\) represents the neutral fixed group, and \(q:T\to U\) gives
the quotient by \(1-\alpha\) on geometric points. The affine hypotheses
allow the use of the linear structure on the dual-number Lie kernels.

`DiagramFixedIsogenyStatement` asks for `DiagramNormInverse`. It asserts
that \(f=q\circ w\) is a central isogeny, with a morphism \(r:U\to W\)
satisfying
\[
  w\circ r\circ q=\sum_{i=0}^{n-1}\alpha^i,\qquad
  r\circ f=[n]_W,\qquad f\circ r=[n]_U.
\]
The sum in `diagramTorusNorm` uses addition of homomorphisms into a
commutative group, hence takes products on points. It is invariant
under \(\alpha\), has connected image and kills the image of
\(1-\alpha\). This explains the factorization through \(U\) and \(W\).
The power identities follow from the fixed and quotient conditions.

The linear equivalence goes from \(\mathfrak u(F)\) to
\(\mathfrak w(F)\). Its inverse is \(df\), and it is itself
\(j=dr/n\). In particular \(dw(j(dq(X)))\) is the average of the
\(d(\alpha^i)(X)\). This fixes the direction and normalization before
any splitting into central and simply connected factors.
