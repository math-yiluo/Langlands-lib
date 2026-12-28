# The closed fibre graph beyond finite tests

`FibreExtensionStatement` is a derived Hilbert space step toward the
weighted Levi trace in Mœglin and Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. I, V.1.2, p. 471. It applies to trace-class
weighted operators including those of infinite rank. In the compact-type
application, the unweighted trace expansion comes from `KTypeTraceStatement`.

Let \(V\) be a complex Hilbert space and \(H_i\) finite-dimensional
subspaces of a common subspace \(F\subset V\), with inclusions
\(e_i:H_i\to V\) and continuous linear maps \(\ell_i:V\to H_i\).
Assume that for every trace-class operator \(S\) on \(V\),
\[
 \sum_i \operatorname{tr}(\ell_i S e_i)=\operatorname{tr}(S).
\]
Both this and the sum below are unordered sums in the sense of `HasSum`.
Fix operators \(M_i\) on \(H_i\), a compact second countable space \(X\)
with Borel probability \(\mu\), a separable complex Hilbert space \(E\),
and a continuous linear map \(j:V\to L^2(X,\mu;E)\). Let \(W:D\to E\)
be linear on a subspace of \(E\) and have closed graph. Suppose each
\(M_i\) acts fibrewise through \(W\), meaning that for every \(v\in H_i\)
the pair \((j e_i v,j e_i M_i v)\) takes values in its graph almost
everywhere.

Then for any \(x,y\in V\) satisfying \(\ell_i y=M_i\ell_i x\) for every
\(i\), the pair \((jx,jy)\) also takes values in this graph almost
everywhere. The exceptional set may depend on the pair.

Suppose in addition that \(r\) is a bounded left inverse to \(j\) and
that \(U,T\) are bounded operators on \(V\), with \(T\) trace class and
\(\ell_i T=M_i\ell_i U\). If \(jUr\) has continuous operator kernel \(A\),
then there is a trace-class operator \(L\) on \(E\) with
\[
 \operatorname{tr}(T)=\operatorname{tr}(L)=
 \sum_i\operatorname{tr}(M_i\ell_i U e_i).
\]
For each \(v\in E\), \(\int_X A(k,k)v\,d\mu(k)\) is in \(D\) and its
image under \(W\) is \(Lv\). Only the ordinary operator \(jUr\) needs the
kernel description.
