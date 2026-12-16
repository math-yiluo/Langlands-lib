# Rational matrices for the hyperbolic unitary plane

Let \(E/F\) be a quadratic field extension and let \(c\) be an \(F\)-algebra
automorphism of \(E\). Write \(A=M_2(E)\), with rows and columns numbered
\(0,1\). For a finite \(F\)-basis \(b\) of \(A\), let \(G\) be
`QuasiSplitUnitary.groupScheme b c`. The basis presents the algebra in the
scheme construction. The matrices below use the hyperbolic basis of the plane,
with Gram matrix \(J=\left(\begin{smallmatrix}0&1\\1&0\end{smallmatrix}\right)\).
The involution is \(m^*=J c(m)^t J\), written `adjoint c m`.

## Coordinates

`rationalUnitaryEquiv b c` identifies the actual sections of \(G\) over
\(\operatorname{Spec} F\) with the subgroup of \(A^\times\) satisfying
\(m m^*=1\). The map `rationalMatrixCoordinates b c` forgets the subgroup and
unit data, giving a monoid homomorphism \(M:G(F)\to M_2(E)\). Both definitions
also make sense for the identity automorphism and require no topology.

These definitions specialize the matrix algebra involution and point model of
[QuasiSplitUnitary](QuasiSplitUnitary.md). `GaloisPointComparison.rationalCoeffEquiv`
changes the test object from the identity morphism to the spectrum of the base
algebra. `SchemeModel.unitaryAffinePointsEquiv` then evaluates the unitary point
in \(F\otimes_F A\). The algebra isomorphism `Algebra.TensorProduct.lid` sends
\(r\otimes m\) to \(rm\). It intertwines the involutions by \(F\)-linearity on
pure tensors and additivity, so `AlgebraInvolution.unitaryEquiv` restricts it to
an isomorphism of the unitary groups.

## Local-field statement

`RationalMatricesStatement` assumes that \(F\) is a nonarchimedean local field
and \(c\ne 1\). The fields and the finite basis index have the same arbitrary
universe. It asserts the following facts about this single map \(M\).

* It is a topological embedding for `rationalPointTopology F G.X` and the
  entrywise topology from `Langlands.LocalField.FiniteExtension.normedField F E`.
* A matrix \(m\) is in its range exactly when \(m m^*=1\), and
  \(M(g^{-1})=M(g)^*\).
* At the identity test object `Over.mk (𝟙 (Spec (CommRingCat.of F)))`, membership
  in the three subgroup functors is equivalent to the equations below, with
  \(m=M(g)\).

  | Subgroup functor | Equations |
  | --- | --- |
  | `diagonal b c` | \(m_{01}=m_{10}=0\) |
  | `upperUnipotent b c` | \(m_{10}=0,\ m_{00}=m_{11}=1\) |
  | `lowerUnipotent b c` | \(m_{01}=0,\ m_{00}=m_{11}=1\) |

* For \(t\in\mathbb G_m(F)\), let \(a\in F\) be the value of the unit given by
  `Gm.affinePointsEquiv` at the identity test. The map on rational points of
  `cocharacter b c` sends \(t\) to a point with matrix
  \(\operatorname{diag}(\iota(a),\iota(a)^{-1})\), where \(\iota:F\to E\) is the
  structure map.

The statement is a derived comparison of Library constructions. The entry
conditions and weights specialize those of
[QuasiSplitUnitaryDynamic](QuasiSplitUnitaryDynamic.md). The topology comparison
comes from `rationalPointsAffineHomeomorph` and
`SchemeModel.unitaryAffinePointsContinuousEquiv`, followed by the identification
of the finite-dimensional module topology with the spectral matrix topology.
