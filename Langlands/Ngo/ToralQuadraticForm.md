# The quadratic polynomial of a bilinear form on toral points

Let \(X\) be a free abelian group of finite rank with a basis \((b_i)_{i\in\iota}\) (the
character lattice of a split torus), and \(k\) a field. The polynomial functions on the split
toral Lie algebra \(k\otimes_{\mathbb Z}X^\vee\) form `toralAlgebra k X`, the symmetric algebra
of \(k\otimes_{\mathbb Z}X\); a character \(\chi\) gives the linear function
`toralLinear k χ` \(=1\otimes\chi\). Its \(k\)-points (algebra maps to \(k\)) are the
homomorphisms \(U : X\to k\), through `toralPoint φ` \(:\chi\mapsto\varphi(1\otimes\chi)\).

Given a bilinear form \(q\) on the points \(X\to k\), the module builds the associated
quadratic polynomial \(\sum_{i,j}\tfrac12\,q(X_i,X_j)\,(1\otimes b_i)(1\otimes b_j)\), with
\(X_i\) the coordinate functions below (`quadratic`). Over a field of characteristic
zero, its mixed second-order coefficient is \((q(U,V)+q(V,U))/2\); for symmetric \(q\) this
recovers \(q(U,V)\), which is the case the module proves (`secondCoeff_quadratic`). If \(q\) is
Weyl invariant, the polynomial is Weyl invariant as well.
Together with the Chevalley restriction theorem this turns a symmetric Weyl-invariant form on the
toral Lie algebra into an adjoint-invariant function on the Lie algebra of a split reductive
group (`Langlands.GroupScheme.InvariantFormExtension`).

## Coordinates

- `dual b i` is the coordinate function \(X_i : X\to k\), \(\chi\mapsto\) the \(i\)-th
  coordinate of \(\chi\) (`dual_apply`).
- `eq_sum_dual`: every point is \(U=\sum_iU(b_i)\,X_i\).
- `apply_eq_sum`: \(q(U,V)=\sum_{i,j}U(b_i)\,V(b_j)\,q(X_i,X_j)\).

## The polynomial

`quadratic b q` is
\[
  \sum_{i,j}\frac{q(X_i,X_j)}2\,(1\otimes b_i)(1\otimes b_j)\in\texttt{toralAlgebra }k\ X.
\]

- `algHom_quadratic`: at a point \(\varphi\) with values \(U\) = `toralPoint φ`, it takes the
  value \(q(U,U)/2\).
- `secondCoeff_quadratic`: if \(k\) has characteristic zero and \(q\) is symmetric, then for
  \(k\)-linear \(a,c : k\otimes X\to k\) restricting to \(U\) and \(V\) on \(X\), the
  \(\varepsilon_1\varepsilon_2\)-coefficient `secondCoeff (quadratic b q) a c` is \(q(U,V)\).
  The coefficient is linear in the polynomial (`secondCoeff_sum`, `secondCoeff_smul`) and on a
  product of linear terms gives \(a(b_i)c(b_j)+a(b_j)c(b_i)\) (`secondCoeff_ι_mul_ι`), so the
  sum is \((q(U,V)+q(V,U))/2\).
- `eq_of_forall_algHom`: over an infinite field, two elements of `toralAlgebra k X` with the
  same value at every point are equal. The basis identifies `toralAlgebra k X` with a
  polynomial ring (`SymmetricAlgebra.equivMvPolynomial`), where this is
  `MvPolynomial.funext`.
- `quadratic_mem_toralInvariants`: let \(P\) be a root datum on \(X\) and suppose \(k\) has
  characteristic zero and \(q(U\circ w,V\circ w)=q(U,V)\) for every element \(w\) of the Weyl
  group (acting on \(X\) by `w.val.weightEquiv`). Then `quadratic b q` lies in the Weyl
  invariants `toralInvariants k P`. A field of characteristic zero is infinite, so by
  `eq_of_forall_algHom` it suffices to compare values at every point \(\varphi\) with values
  \(U\). The point \(\varphi\circ w\) has values \(U\circ w\), so the value of
  \(w\cdot\) `quadratic b q` at \(\varphi\) is \(q(U\circ w,U\circ w)/2=q(U,U)/2\).
