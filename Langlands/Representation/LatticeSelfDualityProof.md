# A perfect invariant pairing on a lattice after scalar extension

`Langlands.Representation.latticeSelfDuality` proves
[`LatticeSelfDualityStatement`](LatticeSelfDuality.md). Let a finite group
\(G\) act on a finite free integral lattice \(X\), and let \(k\) be a field
in which \(|G|\ne 0\). Write \(X_k=k\otimes_{\mathbb Z}X\). The result is a
linear equivalence \(b\) from \(X_k\) to its \(k\)-dual satisfying
\(b(gx)(gy)=b(x)(y)\). It makes no assertion of symmetry or canonicity.

## An integral embedding

Give \(X^*=\operatorname{Hom}_{\mathbb Z}(X,\mathbb Z)\) the action
\((g\varphi)(y)=\varphi(g^{-1}y)\). For a choice of integral coordinates
\(c_i\), `integral_embedding` defines
\[
  f(x)(y)=\sum_{g\in G}\sum_i c_i(gx)c_i(gy).
\]
Right translation reindexes the sum and gives equivariance. If \(f(x)=0\),
then \(f(x)(x)=0\) is a sum of nonnegative squares. The terms for the identity
give \(c_i(x)=0\) for all \(i\), so \(f\) is injective. Its image has the
same rank as \(X^*\) by the dual basis equivalence. Thus the quotient is
finite, and `finite_index` takes its cardinality as a positive integer
\(n\) with \(nX^*\subseteq fX\). This integer may vanish in \(k\).

## Comparison through intermediate lattices

Given an equivariant injection \(f:X\to Y\) with \(nY\subseteq fX\),
`compare` constructs an equivariant injection \(X_k\to Y_k\) by strong
induction on \(n>0\). If \(n\ne 0\) in \(k\), the map \(f_k\) works.
Indeed, `inverse_multiple` constructs \(r(y)=f^{-1}(ny)\), so
\(r_k f_k=n\,\mathrm{id}\).

Otherwise \(k\) has prime characteristic \(p\) and \(n=pm\) with
\(0<m<n\). The stable submodule
\[
   L=\{y\in Y\mid my\in fX\}
\]
contains both \(fX\) and \(pY\). Since \(mL\subseteq fX\), induction gives
an injection \(X_k\to L_k\). It remains to treat the inclusion \(L\to Y\).

### The step with quotient killed by \(p\)

For an equivariant injection \(f:X\to Y\) with \(pY\subseteq fX\), take
\(r(y)=f^{-1}(py)\). Injectivity of \(f\) gives equivariance of \(r\).
Write \(F=f_k\) and \(R=r_k\). Both composites vanish, and
\(\ker F=\operatorname{im}R\). To prove the equality, `exact_mod` first works
over \(\mathbb F_p\). Every tensor there has the form \(1\otimes x\) by
lifting scalars to integers. If \(1\otimes f(x)=0\), the quotient map into
\(Y/pY\) extended to the tensor product gives \(f(x)=py\) for some \(y\).
Hence \(x=r(y)\). The reverse inclusion follows from \(fr=p\,\mathrm{id}\).
`exact_field` uses flatness over \(\mathbb F_p\) and the identification of
iterated scalar extension with scalar extension from \(\mathbb Z\) to \(k\).

Choose a section of \(R\) onto its image and extend it linearly to
\(u:X_k\to Y_k\), so \(RuR=R\). In `equivariant_inverse` the average
\[
  S=|G|^{-1}\sum_{g\in G}g^{-1}u g
\]
is equivariant and still satisfies \(RSR=R\). Now `inject_of_exact` uses
\(T=F+SRS\). If \(Tx=0\), applying \(R\) gives \(RSx=0\), whence \(Fx=0\).
Write \(x=Ry\) by exactness. Then \(x=RSRy=RSx=0\), proving injectivity.
This argument uses the group order only to divide the sum defining \(S\).

## Passage to the dual

Apply the comparison to the integral embedding and compose with
`IsBaseChange.toDualBaseChange`, the natural equivalence
\((X^*)_k\simeq (X_k)^*\) for a finite free lattice. In `dual_invariant`,
evaluation on \(a\otimes\varphi\) and \(1\otimes y\) is unchanged under
simultaneous translation because \(g^{-1}gy=y\). Linearity extends the
identity to all tensors. The resulting map is injective and hence bijective
by equality of the dimensions of a finite-dimensional space and its dual.

This auxiliary argument serves the Weyl group invariant calculation in
Ngô Bảo Châu, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math.
IHÉS **111** (2010), printed p. 49, Corollary 3.8.3. The characteristic
hypothesis in §1.1 on printed p. 8 ensures the Weyl group order is invertible.
The general lattice proof above is independent of the geometric argument.
The source is `ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.
