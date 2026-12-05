# Proof of the exceptional image theorem for genuine principal series

This module proves `kpExceptionalImage : KPExceptionalImageStatement.{u}`
(statement module
`Langlands.Covering.KazhdanPatterson.KPExceptionalImageStatement`).

Let \(F\) be a nonarchimedean local field containing a primitive \(n\)-th
root of unity, with \(n\ne0\) in \(F\), and let \(\widetilde G\) be the
parameter-\(c\) Kazhdan–Patterson cover of \(\mathrm{GL}_r(F)\), \(r>0\),
with a local splitting, a faithful coefficient character and an exceptional
genuine principal-series datum \(P\). The statement asserts that for every
lift of the longest permutation \(w_0\) and every Haar measure on its lifted
inversion subgroup, an intertwiner \(I_0:V(P)\to V(P^{w_0})\) realizing the
absolutely convergent standard integral exists, and that for every such
realizing intertwiner \(I_0\), with image \(E\):

- (a) \(E\) is the irreducible socle of \(V(P^{w_0})\);
- (b) \(E\) is the irreducible head of \(V(P)\), with kernel \(\ker I_0\);
- (e) the normalized Borel Jacquet module of \(E\) is isomorphic to the
  torus representation of \(P^{w_0}\).

The existence comes from the convergence theorem
`kpIntertwiningConvergenceAtCover`, since an exceptional character lies in
the convergence chamber of the longest element.

## Proof

The theorem is one application of `kpExceptionalImage_of`
(`KPExceptionalImageJacquet`), which derives the statement from three
statements of the Library. Each is supplied by its Library proof:

- `KPPrincipalBorelAdjunctionStatement` (Kazhdan–Patterson, Lemma I.2.7) by
  `kpPrincipalBorelAdjunction` (`KPPrincipalBorelAdjunctionProof`);
- `KPIntertwiningRationalityStatement` (the Laurent continuation of the
  pole-cleared standard intertwiners) by `kpIntertwiningRationality`
  (`KPIntertwiningRationalityProof`);
- `KPNormalizedWeylIntertwiningStatement` (Kazhdan–Patterson, Theorem I.2.6)
  by `kpNormalizedWeylIntertwining`
  (`KPNormalizedWeylIntertwiningProof`).

The proofs of (a), (b) and (e) from these inputs are described in the page
of `KPExceptionalImageJacquet`. The comparison of kernels of the standard
integrals that they use is proved in `KPExceptionalImageKernels`, the
nonvanishing of the standard and pole-cleared integrals in
`KPIntertwinerNonvanishing`, the root data of exceptional characters in
`KPExceptionalRootData`, and the isomorphism between the torus
representations of two inducing data with equal central characters in
`KPPrincipalSeriesCentralCharacterIso`.

## Source

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS
59 (1984), §I.2, Theorem I.2.9 and its proof, pp. 72–73 (PDF pp. 39–40).
[DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
