# A polynomial path in a common Lie centralizer

`Langlands.Ngo.jointCentralizerContraction` proves
[`JointCentralizerContractionStatement`](JointCentralizer.md). Let \(p\) be a
split pinning of \(G\) over an algebraically closed field \(k\), with torus
\(i:T\hookrightarrow G\) and positive cocharacter \(\nu=\texttt{p.positiveGm}\).
Suppose \(g\in P(\nu)(k)\) fixes Lie elements \(t,n\) of principal grades zero
and one. We construct a single path
\[
 c\in I_t(k[X])\cap I_n(k[X]),\qquad c(1)=g,\qquad c(0)=i(z)
 \quad\text{for some } z\in T(k),
\]
where \(I_y\) denotes `Lie.elementCentralizer G y.toMul`.

## Why the whole path fixes both elements

By `Dynamic.mem_parabolic`, the map \(a\mapsto \nu(a)g\nu(a)^{-1}\) extends
from \(\mathbb G_m\) to a morphism \(e\) on the affine line. Fix this extension
once. Consider any \(y\) of principal grade \(m\) fixed by \(g\). By
`principalGrade_eq_weightSpace_positiveGm`, its weight for \(\nu\) is the
character \(\chi(a)=a^{dm}\) with \(d=\texttt{p.positiveScale}\).

On a commutative \(k\)-algebra \(A\), write \(y_A\) for the extended Lie
vector. If \(h\in I_y(A)\), `Lie.mem_elementCentralizer_adjoint_iff` gives
\(\operatorname{Ad}(h)y_A=y_A\). For \(a\in A^\times\), the weight equation at
\(a^{-1}\) and linearity give
\[
 \operatorname{Ad}(h)\operatorname{Ad}(\nu(a)^{-1})y_A
 = \operatorname{Ad}(h)\bigl(\chi(a^{-1})y_A\bigr)
 = \chi(a^{-1})y_A
 = \operatorname{Ad}(\nu(a)^{-1})y_A.
\]
Applying \(\operatorname{Ad}(\nu(a))\) shows that \(\nu(a)h\nu(a)^{-1}\)
belongs to \(I_y(A)\). This is `conjugate_mem`.

The equation at \(g\) gives \(g\in I_y(k)\) by the affine centralizer
criterion and the identity law for coefficient change. On each affine test
mapping to the punctured line, take \(h\) to be the pullback of \(g\) and
\(a\) the pullback of the multiplicative coordinate. The calculation proves
membership of the orbit in the subgroup functor on the punctured line.

The pinning supplies smoothness of \(G\), hence local finite type. Since
\(G\) is affine, `Lie.elementCentralizer_isClosedRepresentable` realizes
\(I_y\) by a closed immersion. In `extension_mem`, the factorization of the
orbit through this immersion extends over the affine line by
`AffineLine.exists_lift_of_unitInclusion`. Thus \(e\) itself belongs to
\(I_y\) on the whole line. Applying `extension_mem_elementCentralizer` with
\((y,m)=(t,0)\) and \((n,1)\) gives both memberships for the same \(e\).

## Polynomial coordinates and the endpoints

`parameter` maps the affine test \(\operatorname{Spec} k[X]\) to the product
of the base test with the affine line by the structure map and the function
\(X\). Pulling \(e\) back along this map gives \(c\) and preserves both subgroup
memberships. The lemma `specialize` checks that precomposing with the
spectrum of `Polynomial.aeval b` gives the section at \(b\). Indeed, the first
projection becomes the identity since evaluation preserves constants.
Naturality of `Scheme.ΓSpecIso` identifies the second coordinate with the
value of \(X\), which is \(b\).

At one, `Dynamic.IsOrbitExtension.evalOne` recovers \(g\). At zero, the value
is a limit of the orbit, so `Dynamic.HasLimit.mem_centralizer` puts it in
\(Z_G(\nu)(k)\). By `SplitPinning.centralizer_positiveGm` this subgroup functor
is the range of \(i\). Its membership criterion produces the required \(z\).

## Origin and scope

This is an auxiliary argument for the component problem of Ngô Bảo Châu,
*Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS **111**
(2010), §2.3, Proposition 2.3.1 and Corollary 2.3.2, p. 32. The height
convention and the pinned sum of simple root vectors come from §§1.1–1.2,
pp. 8–9. The source is `ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.
The path argument uses homogeneity alone for \(n\) and requires no
characteristic bound. Identifying which torus elements can occur for a
particular \(n\) lies outside this assertion.
