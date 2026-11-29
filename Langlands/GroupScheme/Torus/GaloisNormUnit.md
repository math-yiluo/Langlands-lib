# The Galois norm after the scalar-extension unit

Let \(L/k\) be a finite Galois extension of fields and \(T\) an affine
commutative group scheme over \(k\), locally of finite type. The module
`Langlands.GroupScheme.Torus.GaloisNorm` builds the algebraic norm
\(N : \operatorname{Res}_{L/k}(T_L) \to T\) as `GaloisNorm.norm k L T`.
The module `Langlands.GroupScheme.AffineWeilUnit` builds the unit
\(\eta : T \to \operatorname{Res}_{L/k}(T_L)\) of scalar extension and
Weil restriction as `AffineWeil.unit k L T.toGrp`. This file proves that
\(N \circ \eta\) is the \([L:k]\)-th power map on points.

## Statements

- `affineBaseChangeEquiv_affinePointsBaseChangeMulEquiv` is a general
  comparison. Let \(C \to D \to A\) be a tower of commutative rings and
  \(G\) a group scheme over \(C\). There are two identifications of the
  \(A\)-points of \(G\) with the \(A\)-points of \(G_D\):
  `affinePointsBaseChangeMulEquiv C D A G` and
  `Lie.affineBaseChangeEquiv C D G A`. The lemma shows they are inverse
  to each other. Both are built from the universal property of the
  pullback defining \(G_D\), so the proof compares the underlying
  morphisms using `affinePointsBaseChangeMulEquiv_symm_left`.
- `GaloisNorm.unit_norm_affinePoints`: for every commutative
  \(k\)-algebra \(A\) and every point \(p \in T(A)\),
  \(N(\eta(p)) = p^{[L:k]}\).
- `GaloisNorm.unit_norm_rationalPoints`: the same identity on rational
  points, \(N(\eta(y)) = y^{[L:k]}\) for \(y \in T(k)\).

## Proof

On \(A\)-points, \(\eta\) sends \(p\) to its coefficient extension
\(p \mapsto 1 \otimes p \in T(L \otimes_k A)\)
(`AffineWeil.unit_affinePoints`). The norm \(N\) acts on a point
\(x \in T(L \otimes_k A)\) as the tensor-point norm
\(\prod_{\sigma \in \operatorname{Gal}(L/k)} \sigma(x)\), descended to
\(T(A)\) (`GaloisNorm.norm_affinePoints`). The two descriptions use the
two pullback identifications compared above. Once these are matched,
`TensorGaloisPoint.norm_extend` computes the norm of an extended point:
each of the \([L:k]\) conjugates of \(1 \otimes p\) equals
\(1 \otimes p\), so the product is \(p^{[L:k]}\).

The rational statement follows by applying
`GaloisPointComparison.rationalCoeffEquiv k T.toGrp`, which identifies
rational points with \(k\)-points and is compatible with morphisms
(`GaloisPointComparison.rationalCoeffEquiv_map`).

This is the familiar identity \(N_{L/k}(t) = t^{[L:k]}\) for
\(t \in T(k)\), which is used for instance in Kaletha–Prasad,
*Bruhat–Tits Theory: A New Approach* (2023), Appendix B.6, where the
norm of a torus \(T\) from a finite tame extension \(L/k\) for which
\(T_L\) is induced is compared with \(d\)-th powers.
