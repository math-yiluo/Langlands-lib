# The geometric Chevalley sequence on Tate spaces

`Langlands.AbelianScheme.geometricChevalleyTate` proves
[`GeometricChevalleyTateStatement`](GeometricChevalleyTate.md).
Let \(k\) be algebraically closed with \(\ell\ne 0\) in \(k\).
Write \(q:G\to A\) for the given smooth surjective homomorphism from
a smooth connected commutative group of dimension \(d\) to an abelian
variety of dimension \(a\). Its scheme-theoretic kernel \(R\) is smooth,
affine and connected.

## Exactness and the lift

Take the identity of \(\operatorname{Spec} k\) as test object. The integral
Tate module \(T_\ell(H)\) consists of compatible systems in
\(H(k)[\ell^n]\). The proof of `tateSpace_shortExact` starts with
\[
  0\longrightarrow T_\ell(R)\longrightarrow T_\ell(G)
    \xrightarrow{T_\ell(q)}T_\ell(A)\longrightarrow 0.
\]

* `GroupScheme.Tate.PrimeAdic.map_kernelι_injective` compares two
  systems with the same image. At each level the underlying sections
  agree after composition with the kernel inclusion. This inclusion is
  a monomorphism, so the sections agree and hence the systems agree.
* [`map_kernelι_exact`](Tate/PrimeAdicExactness.md) gives exactness
  in the middle. [`chevalleyQuotientTateSurjective`](ChevalleyQuotientTateSurjectiveProof.md)
  lifts a compatible system on \(A\) to one on \(G\).

`baseChange_shortExact` extends scalars first to \(\mathbf Q_\ell\)
from \(\mathbf Z_\ell\), then to \(\overline{\mathbf Q}_\ell\) from
\(\mathbf Q_\ell\). The first extension is flat by `padic_flat` and the
second is a field extension. Flatness preserves injectivity and middle
exactness, and tensoring preserves surjectivity. The two successive
base changes of each map give precisely `CommGroupScheme.tateSpaceMap`.
Writing \(V(H)\) for the resulting `TateSpace`, the surjection
\(V(q)\) therefore admits a linear right inverse by
`LinearMap.exists_rightInverse_of_surjective`. This gives a lift
\(\beta:V(A)\to V(G)\) with \(V(q)\circ\beta=\mathrm{id}\).

## Dimensions

`GroupScheme.quasiCompact_of_smooth_connected` supplies the
quasi-compactness of \(G\) needed by
[`commutativeChevalleyTateRank`](CommutativeChevalleyTateRankProof.md).
It follows that the rational Tate module of \(G\) is finite dimensional
of dimension at most \(d+a\). Under the ring isomorphism
\(\Gamma(\operatorname{Spec} k,\mathcal O)\simeq k\), the image of
\(\ell\) is nonzero and hence a unit. Applying
[`Tate.PrimeAdic.geometricPrimeAdicRank`](Tate/GeometricPrimeAdicRankProof.md)
at the identity point gives finite dimensionality and dimension \(2a\)
for the rational Tate module of \(A\). Extending the coefficient field
preserves finite dimensionality and both ranks (`Module.finrank_baseChange`).
Finally, \(V(R)\) is finite dimensional by its injection into \(V(G)\).

## Relation to Ngô's argument

In Ngô Bảo Châu, *Le lemme fondamental pour les algèbres de Lie*,
Publ. Math. IHÉS **111** (2010), §7.1.4, pp. 111–112, the group \(G\)
is the neutral component of a geometric fibre. The proof here supplies
the pointwise Tate sequence and a linear lift of the kind used in
Lemma 7.7.5, p. 130. The lift has no equivariance requirement. The
comparison with the stalk of the cohomological Tate sheaf, the
polarization and the specialization argument are separate.

The registered source is `ngo-2010-fundamental-lemma-published`
(SHA-256 `63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`).
