# Regular stable Lie classes in the bilinear classical groups

Let \(F\) be a field of characteristic zero, and let \(K\) be an
algebraic closure of \(F\). Consider the following isometry group schemes
\(G\) and invariants \(\chi\) of skew-adjoint matrices.

* For `SplitBC.gram b n F`, impose determinant one in the odd orthogonal
  family. In both the symplectic and odd orthogonal families use
  \((\operatorname{tr}(A^{2j+2}))_{0\leq j<n}\).
* For `EvenOrthogonal.gram m d`, with \(d\in F^\times\), impose determinant
  one. Use `EvenOrthogonal.evenInvariant`, which includes the traces of
  the first \(m\) positive even powers and the signed Pfaffian sum for
  the product of the Gram matrix with \(A\) in the specified pairing of
  the indices.

`Langlands.Endoscopy.Tempered.ClassicalStableStatement` asserts in each
case that \(G\) is affine and locally of finite type over \(F\). The
differential of the defining inclusion gives an \(F\)-linear equivalence
\(L\) between its rational Lie algebra and the indicated matrix Lie
space. For \(x\) with toral centralizer (`LieKernel.Regular G x`) and
every rational Lie vector \(y\),
\[
 \chi(Ly)=\chi(Lx)\quad\Longleftrightarrow\quad
 y\in\texttt{LieKernel.stable}\ G\ K\ x .
\]

This identifies the full invariant fibers used to compare regular
orbital integrals with the Lie algebra character expansion in AGIKMS,
Appendix D.4, pp. 188–189. It is a derived algebraic comparison. The
right hand side means conjugacy over \(K\), and the fiber can contain
several rational orbits.
