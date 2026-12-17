# The trace formula on rational quotient objects

`QuotientTraceStatement` states the groupoid form of Ngô, *Le lemme
fondamental pour les algèbres de Lie*, Proposition 8.1.6, pp. 136–138.
Let \(G\) be a finite type commutative group scheme over a finite
field \(k\), acting on a separated finite type \(k\)-scheme \(X\).
An object \(A\) of `PresheafTorsor.QuotientObject` consists of an
fppf sheaf torsor \(P\) under \(G\) and an equivariant map \(a:P\to X\).
Arrows are torsor isomorphisms compatible with the maps to \(X\).

The statement gives finiteness of the groupoid, smoothness of the
discrete Galois module \(G(\bar k)\) and a class function
\(\mathrm{cl}\) with values in its first continuous cohomology.
`IsTorsorClass` requires geometric sections to exist. For each such
section \(x\), it specifies \(\mathrm{cl}(A)=[z_x]\), where the
continuous cocycle satisfies
\[
 z_x(g)\cdot g(x)=x
\]
for every Galois element \(g\). In particular, with \(\sigma\)
geometric Frobenius, \(z_x(\sigma)\cdot\sigma(a(x))=a(x)\).

For \(\ell\) invertible in \(k\) and a character
\(\kappa:H^1(k,G(\bar k))\to\overline{\mathbf Q}_\ell^\times\),
`torsorWeight` assigns \(\kappa(\mathrm{cl}(A))\) to \(A\).
The statement supplies an invariant component character \(\chi\)
with `IsComponentLift` for \(\kappa\) and asserts
\[
 |G^0(k)|\sum_{[A]}
 \frac{\kappa(\mathrm{cl}(A))}{|\operatorname{Aut}(A)|}
 =
 \sum_i(-1)^i\operatorname{Tr}\bigl(
 \sigma\mid H^i_c(X_{\bar k},\overline{\mathbf Q}_\ell)_{\chi\circ c}
 \bigr)
\]
where \(c\) is the component map. The operator on the simultaneous
translation eigenspace is specified by its inclusion into the ambient
compact support group, as in `SchemeTrace`.

The reduction uses `QuotientTwistsStatement`. The stabilizer of a
geometric point is closed in the finite type geometric group by
separatedness of \(X\), hence quasi-compact. Under the equivalence
of groupoids, `IsComponentLift` gives
\(\kappa([z_x])=\chi(c(z_x(\sigma)))\). This is exactly the weight
in `SchemeTraceStatement`, with the same automorphism orders.
`PointCharacterStatement` provides the lift since the component
group is finite. This module gives the formulation without a proof.
