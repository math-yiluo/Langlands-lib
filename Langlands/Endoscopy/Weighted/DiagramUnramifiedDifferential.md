# The unramified diagram on geometric torus Lie algebras

Waldspurger, *A propos du lemme fondamental pondéré tordu*, §5.3, p. 151,
passes from a comparison on rational cocharacters to an inverse on Lie
algebras. `DiagramUnramifiedDifferentialStatement` gives this passage for
the middle arrows of the isogeny chain. The tori and conjugations come
from *L’endoscopie tordue n’est pas si tordue*, manuscript §3.2, p. 26,
and §5.9(ii), pp. 69–70.

Let \(K=F^{\mathrm{sep}}\). Write \(B\) for the endoscopic torus,
\(W\) for the neutral fixed torus and \(f:W\to B\) for the inclusion
followed by the quotient map. Use the
[cocharacter comparison](DiagramUnramifiedCoordinates.md) with maps
\(e:X_*(B)\simeq A'.Y\), \(i:X_*(W)\hookrightarrow A.Y\).
The statement asserts the existence of `Differential P` for every such
comparison \(P\).

* `endoChar` and `fixedChar` are dual to \(e\) and \(i\) under the
  integral pairings.
* `tangent` identifies \(K\otimes A'.Y\) with \(\operatorname{Lie}(B)(K)\).
  `inverse` is the inverse of \(df\) over \(K\). Its restriction to
  vectors from \(F\) agrees with the [rational norm inverse](DiagramFixedIsogeny.md).
* `diagramGeometricDifferential` takes the coefficient of the infinitesimal
  parameter in a character value. On extensions of rational vectors this
  is `torusDifferential`. For \(Y=\mathrm{tangent}(y)\), `evalB` and
  `evalW` give
  \[
    d(e^*\chi')(Y)=\langle\chi',y\rangle,\qquad
    d(i^*\chi)((df)^{-1}Y)=\langle\chi,Jy\rangle
  \]
  for every section \(J\) of the reference projection with image in
  the fixed subspace.

The identities come from differentiating the character and cocharacter
pairings. The square \(i\) followed by projection equals \(e f_*\), so
the coordinates of the inverse give the unique section in the fixed
subspace. This formulation allows a geometric torus representative of
a rational conjugacy class, even when the class misses the rational Lie
algebra of \(B\).
