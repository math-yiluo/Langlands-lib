# Restriction indices and the dual determinant

`Langlands.Stabilization.Descent.tamagawaLattice` proves
`TamagawaLatticeStatement`, the calculation of VII.7.14(7) in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, pp. 914–915. The notation is that of the statement's page:
\(L_G\) and \(L_H\) are the lattices `LG` and `LH`, \(v\) is covolume
for the Haar measure `μ`, and \(x=|\ker r|/[B:r(M)]\). The proof
combines two private lemmas of the module, an index identity in the
intermediate group \(M\) and a determinant computation of the dual
covolumes.

## The index identity

The lemma `restriction_index` holds for any additive groups.
Let \(\varphi=rf\). Its injectivity gives \(f(A)\cap\ker r=0\).
Consequently \([f(A)+\ker r:f(A)]=|\ker r|\), by the relative index
of a sum and the relative index formula for cardinalities. The index
of the image under \(r\) is
\[
 [B:\varphi(A)]=[M:f(A)+\ker r]\,[B:r(M)].
\]
Multiplication by \(|\ker r|\) and the index formula in the tower
\(f(A)\subseteq f(A)+\ker r\subseteq M\) give
\[
 |\ker r|\,[B:\varphi(A)]=[M:f(A)]\,[B:r(M)].
\]
This accounts for the kernel and the cokernel of \(r\) of p. 915
directly in \(M\), without a freeness assumption on \(M\).

## The dual covolumes

The lemma `dual_covolume` proves
\(v(L_H)=[B:\varphi(A)]\,v(L_G)\). Transport the dual bases of the
given bases of \(A\) and \(B\) by `j` and `k`, and regard the first
transported basis, a basis of \(L_G\), as a real basis of the ambient
space. By evaluating each dual coordinate and using the compatibility
of `j`, `k` and \(\varphi^\vee\), the matrix of the second transported
basis in this real basis is the transpose of the integral matrix of
\(\varphi\) in the given bases, cast to the reals. The determinant
formula for a lattice covolume gives \(v(L_H)\) as the absolute
determinant of this matrix times the measure of the fundamental domain
of the first basis, which is \(v(L_G)\). The absolute determinant is
\([B:\varphi(A)]\), since the image under \(\varphi\) of the given
basis of \(A\) is a basis of \(\varphi(A)\).

## Conclusion

The determinant computation is the first conclusion. Multiplying it
by \(|\ker r|/[B:r(M)]\), dividing the index identity by the nonzero
index \([B:r(M)]\) and substituting gives the second conclusion,
\(x\,v(L_H)=[M:f(A)]\,v(L_G)\).
