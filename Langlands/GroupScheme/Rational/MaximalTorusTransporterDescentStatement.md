# Geometric transporters of maximal tori and rational conjugacy

`Langlands.GroupScheme.MaximalTorusTransporterDescentStatement.{u}` concerns
an arbitrary characteristic-zero field \(F\), a chosen algebraic closure
\(K/F\) in the same universe `u`, and a connected reductive group scheme
\(G/F\). There is no topology or splitness hypothesis. Fix two maximal
\(F\)-torus embeddings \(i:T\to G\) and \(j:S\to G\), in the sense of
[`IsMaximalTorus`](../Torus/Maximal.md).

1. There are \(g\in G_K(K)\) and an isomorphism \(e:T_K\simeq S_K\) of
   commutative group schemes with
   \(\operatorname{Int}(g)\circ i_K=j_K\circ e\), where
   \(\operatorname{Int}(g)(x)=gxg^{-1}\).
2. Take another maximal \(F\)-torus embedding \(j':S'\to G\). For **any**
   such transporters \((g,e)\) to \(j_K\) and \((h,e')\) to \(j'_K\), put
   \(c_x(\sigma)=x^{-1}\sigma(x)\), using `rationalConjugate` for
   \(\sigma\in\operatorname{Aut}(K/F)\). Suppose some
   \(n\in N_{G_K}(T_K)(K)\) satisfies
   \[
     c_h(\sigma)=n^{-1}c_g(\sigma)\sigma(n)\quad\text{for every }\sigma.
   \]
   Then [`SubgroupConjugate j j'`](SubgroupConjugacy.md) holds. That is,
   there are \(a\in G(F)\) and an \(F\)-group scheme isomorphism
   \(d:S\simeq S'\) with \(\operatorname{Int}(a)\circ j=j'\circ d\).

Here `normalizerPoints` requires conjugation to induce an automorphism of
\(T_K\) compatible with \(i_K\). In particular every \(n=i_K(t)\) with
\(t\in T_K(K)\) qualifies, via the identity automorphism. The two functions
\(c_x\) take values in this normalizer by
[`inv_mul_rationalConjugate_mem_normalizerPoints_of_transporters`](TorusConjugatorGaloisCocycle.md).
Their cocycle convention is \(c_x(\sigma\tau)=c_x(\sigma)\sigma(c_x(\tau))\).
The implication uses the displayed pointwise relation directly, so it needs
no separate continuity or finite-extension premise.

## Origin and scope

The first part specializes James S. Milne, *Algebraic Groups* (2017),
Theorem 17.82 and the separably closed case following Theorem 17.87,
printed pp. 379–380 (PDF pp. 395–396). Maximality is preserved under field
extension, so one may apply conjugacy over the chosen \(K\). The isomorphism
of embedded tori expresses equality of the conjugated subgroup schemes.
Source `milne-2017-algebraic-groups`, SHA-256
`899b0f44f3c3ccfbaf5ed1cf9c180be7a8016b1c0e9709ca0c206304e5bd1cd0`.

The second part is a derived descent step for the finiteness assertion in
David Renard, *Représentations des groupes réductifs p-adiques*, 9 July 2026,
§ V.2.1, printed p. 104 (PDF p. 110), source
`renard-2026-representations-groupes-reductifs-padiques`, SHA-256
`7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`.
Renard states finiteness of rational conjugacy classes over a
characteristic-zero nonarchimedean local field. The implication here follows
by descending the fixed point \(hn^{-1}g^{-1}\) and then the conjugacy of
subgroups. It makes no finiteness assertion.
