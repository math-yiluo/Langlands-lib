# A common integral matrix for the two origin tori

`Facet.OriginTorusMatricesStatement` concerns a chart `C`, a split chart `S`
and a common choice `T : OriginMatrices C S` of Chevalley representations.
Let \(K\) be the separable closure of the local field \(F\), let \(O\) be its
valuation ring, and let \(\Omega\) be the algebraic closure of the finite
field \(k\). Write \(\rho : O \to \Omega\) for `B.integerResidue`.

Suppose \(f : D.X \to O\) satisfies \(f(0)=1\) and
\(f(\chi+\psi)=f(\chi)f(\psi)\). There exist an element
\(g\in\mathrm{GL}_{T.n}(O)\), a point \(h\) of the generic split torus
over \(K\), and a point \(h'\) of the residue split torus over \(\Omega\)
with the following properties.

* For every \(\chi\), the character indexed by \(\chi\) via `C.L.weight`
  takes value \(f(\chi)\) in \(K\) at \(h\). The character indexed via
  `S.L.weight` takes value \(\rho(f(\chi))\) at \(h'\).
* After the two torus inclusions, the matrices `modelMatrix` in the
  representations `T.generic` and `T.special` equal the images of \(g\)
  by \(O\to K\) and \(\rho\), respectively.

This is the matrix comparison needed for the torus clause of
`Chart.OriginLifts`. It uses the two pinnings and the common weights from
`FacetOriginMatrices`. Lifting the matrix to a section of a group scheme
is a separate step.
