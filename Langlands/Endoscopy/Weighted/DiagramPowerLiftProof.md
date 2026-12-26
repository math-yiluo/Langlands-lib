# A rational lift through the neutral fixed torus: proof

`Langlands.Endoscopy.Weighted.diagramPowerLift` proves
`DiagramPowerLiftStatement` from the module
`Langlands.Endoscopy.Weighted.DiagramPowerLift`. This is the group version
of the lifting step in Waldspurger, *L’endoscopie tordue n’est pas si
tordue*, §3.2, used in *A propos du lemme fondamental pondéré tordu*, §5.4.
The proof follows the argument sketched on the statement page.

Let \(F\) be a non-archimedean local field of characteristic zero with
residue characteristic \(p\), \(\Omega\) its separable closure and
\(\Gamma=\mathrm{Gal}(\Omega/F)\). Let \(b:U\to H\) be a maximal torus of a
connected reductive group, \(\beta\) an automorphism of the torus \(S\)
with \(\beta^m=1\), where \(m>0\) is prime to \(p\), \(w:W\to S\) the
neutral fixed torus of \(\beta\), and \(\pi:S\to U\) the quotient by
\(1-\beta\) on \(\Omega\)-points. Points over \(\Omega\) carry the
topology of regular-function evaluation, with the spectral-norm topology
on \(\Omega\) (`LocalGalois.Separable.sepClosureTopology`). Let \(u\) be a
\(\Gamma\)-fixed point of \(H\) in the image of \(b\) whose cyclic
closure \(\overline{\langle u\rangle}\) is compact and with
\(u^{p^n}\to 1\).

## Auxiliary results

The namespace `DiagramPowerLiftProof` contains four lemmas.

* `exists_exponent`: if \(p\) and \(m\) are coprime and \(m>0\), then for
  each \(n\) there is \(e<m\) with \(m\mid 1+e\,p^n\). In `ZMod m`, take
  \(e\) to be the representative of \(-v^{-1}\), where \(v\) is the unit
  \(p^n\) (`ZMod.unitOfCoprime`).
* `exists_root_mem_closure`: let \(G\) be a Hausdorff topological group
  and \(u\in G\) with \(\overline{\langle u\rangle}\) compact and
  \(u^{p^n}\to1\). Then some \(t\in\overline{\langle u\rangle}\)
  satisfies \(t^m=u\). Choose \(e_n\) by `exists_exponent` and write
  \(1+e_np^n=m\,k_n\). Put \(s_n=u^{k_n}\). Then
  \(s_n^m=u\,(u^{p^n})^{e_n}\). For each fixed \(j<m\), \((u^{p^n})^j\to1\).
  So for every neighbourhood \(V\) of \(1\), eventually \((u^{p^n})^j\in V\)
  for all \(j<m\) at once (`Filter.eventually_all_finset`). Hence
  \((u^{p^n})^{e_n}\to1\) and \(s_n^m\to u\). By compactness the sequence
  \(s_n\) has a cluster point \(t\in\overline{\langle u\rangle}\)
  (`IsCompact.exists_mapClusterPt`). Then \(t^m\) is a cluster point of
  \(s_n^m\). It equals \(u\) because \(G\) is Hausdorff
  (`eq_of_nhds_neBot`).
* `groupHom_nsmul_hom`: for a homomorphism \(f\) of commutative group
  schemes, the underlying morphism of \(k\cdot f\) is the \(k\)-th
  pointwise power of that of \(f\). The proof is induction on \(k\).
* `continuous_galois`: every \(\sigma\in\Gamma\) is continuous for the
  spectral-norm topology. The spectral norm is invariant under
  \(F\)-automorphisms (`spectralNorm_eq_of_equiv`), so \(\sigma\) is an
  isometry (`AddMonoidHomClass.isometry_of_norm`).

## The main proof

1. *Instances.* The group \(H\) is affine, since a connected reductive
   group has affine structure morphism. The tori \(U,S,W\) are affine by
   `IsTorus.isConnectedReductive_of_fieldSplitting`. Hence
   \(H(\Omega)\) is a Hausdorff topological group
   (`affinePointsIsTopologicalGroup`, `affinePointsT2Space`). The
   maximal torus \(b\) is a closed immersion.
2. *The root.* `exists_root_mem_closure` applied in \(H(\Omega)\) gives
   \(t\in\overline{\langle u\rangle}\) with \(t^m=u\). This is the first
   conclusion.
3. *The root lies in the torus.* By `isClosedEmbedding_affinePointsTarget`,
   \(b\) induces a closed embedding \(U(\Omega)\to H(\Omega)\). Its image is
   a closed subgroup containing \(u\), hence containing
   \(\overline{\langle u\rangle}\). So \(t=b(t')\) for some
   \(t'\in U(\Omega)\).
4. *The root is rational.* For \(\sigma\in\Gamma\), the action of
   \(\sigma\) on \(H(\Omega)\) is `affinePointMap` along \(\sigma\). It is
   continuous by `continuous_affinePointMap` and `continuous_galois`.
   Its fixed set is therefore closed. This set contains every power of
   \(u\) (`smul_zpow'`), so it contains \(t\). Homomorphisms of group
   schemes commute with the action of \(\Gamma\) on points
   (`affinePointsTarget_naturality`). Since \(b\) is injective on points,
   \(t'\) is \(\Gamma\)-fixed.
5. *The lift.* `diagramFixedIsogeny` proves `DiagramFixedIsogenyStatement`.
   Applied to \(\beta\), \(m\), \(w\) and \(\pi\), it gives
   `DiagramNormInverse`, whose morphism \(r:U\to W\) satisfies
   \(\pi\circ w\circ r=[m]_U\). In Lean this is the field `right`,
   `r ≫ w ≫ π = groupHom (m • 𝟙 U)`, where `≫` composes in diagram
   order. Put \(x=r(t')\). It is \(\Gamma\)-fixed by equivariance of
   \(r\). By `groupHom_nsmul_hom`, \([m]_U\) is \(y\mapsto y^m\) on
   points, so
   \[
     b(\pi(w(x)))=b\big((\pi\circ w\circ r)(t')\big)=b(t'^m)=t^m=u .
   \]
   This is the second conclusion.
