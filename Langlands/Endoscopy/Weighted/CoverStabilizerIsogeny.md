# Geometric character maps for the two stabilizers

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §4.4,
pp. 144–146, compares measures through the central covering. This module
derives the corresponding product isogeny of character lattices from the
covering and the Lie projection.

Work over a nonarchimedean local field \(F\) of characteristic zero. Write
\(i:H\to G\) for the simply connected derived cover followed by inclusion,
\(Z\) for the central torus of a covering reduction, and \(p\) for the
cover Lie projection. Assume the reduction has `PowerData`. Let \(V,W\)
represent the full centralizers of \(Y,X\) respectively, with
\(X=p(\operatorname{Ad}(g)Y)\) for a rational \(g\).

`StabilizerTorus.translate` conjugates the inclusion of \(V\) by \(g\)
and uses functoriality of the element centralizer to prove representability
at the translated vector. Its abstract torus is still \(V\). The image of
\(Z\) belongs to this centralizer, since a central point commutes with the
tangent vector after every affine refinement.

Write \(Y'\) for the translated vector. By the defining property of the
projection, \(Y'-di(X)\) lies in the Lie centre. The reduction realizes this
difference as the image of a tangent vector of \(Z\), so its scheme
centralizer is all of \(G\). Removing this central summand and applying
`CoverDifferential.centralizer_comap` identifies the inverse image under
\(i\) of the centralizer of \(Y'\) with the centralizer of \(X\).
This proves `preimage_eq` on subgroup functors.

`stabilizer_section` now restricts the given power section to the product
\(Z\times W\to V\). Its exponent \(n\) is positive since it is coprime to
the residue characteristic. Finally `stabilizerIsogeny` applies
`TorusIndex.ofPowerSection` over a separable closure. It constructs
Galois-equivariant integral maps between \(X^*(V)\) and
\(X^*(Z)\oplus X^*(W)\) with both composites multiplication by \(n^2\).
The argument permits ramified stabilizers.
