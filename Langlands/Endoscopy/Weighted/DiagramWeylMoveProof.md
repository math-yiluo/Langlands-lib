# Proof: extending a centralizer Weyl action to the reference torus

`Langlands.Endoscopy.Weighted.diagramWeylMove` proves exactly
`DiagramWeylMoveStatement.{u, v}` from the unchanged module
[`Langlands.Endoscopy.Weighted.DiagramWeylMove`](DiagramWeylMove.md). The statement page
gives the source, Waldspurger, *À propos du lemme fondamental pondéré tordu*, Math. Ann. 343
(2009), §5.2, p. 149, together with the notation \(W\subset S\), \(c:S\to T\), \(g_0\),
\(J=(G^\theta)^\circ\) and its simply connected derived cover \(C\) with reference maximal
torus \(R\).

The proof has two parts.

- `DiagramWeylMoveProof.diagramWeylMove_of_pinnedNormalizer` derives
  `DiagramWeylMoveStatement` from `DiagramPinnedNormalizerStatement`.
- `diagramWeylMove` applies it to `diagramPinnedNormalizer`, the proof of that statement in
  [`Langlands.Endoscopy.Weighted.DiagramPinnedNormalizerProof`](DiagramPinnedNormalizerProof.md).

The helper results are in the namespace
`Langlands.Endoscopy.Weighted.DiagramWeylMoveProof`. Throughout, \(\Omega\) is the separable
closure of \(F\). A *geometric point* of an \(F\)-group \(G\) is an element of
`G.affinePoints (CommAlgCat.of F Ω)`. `GeometricLie.sectionOver Ω` turns it into a rational
point of the base change \(G_\Omega\). "Normalizes \(T\) with action \(w\)" means
`IsNormalizingPoint`: \(i\circ\operatorname{int}(n)=w\circ i\) for the inclusion \(i\) of the
torus.

## General helpers

These hold over an arbitrary base scheme.

- `cancel_mono_grp`: a morphism of group schemes whose underlying scheme morphism is a
  monomorphism can be cancelled on the right.
- `exists_isNormalizingPoint_of_centralizer`: suppose \(m\) normalizes a torus \(U\to H\) and
  the centralizer of \(U\) is represented by a monomorphism \(i:T\to H\) from a torus. Then
  \(m\) normalizes \(T\) with some action \(\sigma\). The proof uses
  `torusCentralizer_comap_innerIso_normalizer` to see that conjugation by \(m\) and by
  \(m^{-1}\) preserves the subgroup functor `SubgroupFunctor.range i`. Then
  `torusNormalizer_le_normalizerPoints` gives \(\sigma\).
- `exists_isNormalizingPoint_ambient`: a variant for a point of a subgroup \(D\to G\). The
  action \(\sigma\) on \(T\) is compatible with the given action on \(U\) along
  \(w:U\to T\).
- `groupHom_comm_of_fixed`: suppose \(n\) is fixed by an automorphism \(\alpha\) of \(G\)
  restricting to \(\beta\) on \(T\), and \(n\) normalizes \(T\) with action \(\sigma\). Then
  \(\sigma\beta=\beta\sigma\). This is checked after composition with the monomorphism
  \(T\to G\).
- `isNormalizingPoint_transport`, `isNormalizingPoint_transport_of_eq`,
  `groupHom_comm_transport`, `restrict_transport`, `torus_square_transport`: transport of
  normalizing points, commutation relations and compatibilities along an isomorphism
  \(c:T_1\cong T_2\). Where conjugation by \(g\) carries \(T_1\to G\) onto \(T_2\to G\), the
  transported point is \(gng^{-1}\).
- `groupHom_injective`, `commute_comp`, `innerIso_hom_comm`, `isNormalizingPoint_of_mem`:
  morphisms of commutative group schemes are determined by their group morphisms;
  homomorphisms preserve commuting points; inner automorphisms of a commutative group scheme
  are trivial; so a point of a commutative subgroup \(T\) normalizes \(T\) with the identity
  action.

## Points over the separable closure

- `sec_map`, `sec_mul`, `sec_inv`: `GeometricLie.sectionOver Ω` is compatible with group
  morphisms, products and inverses.
- `range_map_conj`: suppose a geometric point \(x\) of \(M\), viewed as a rational point of
  \(M_\Omega\), normalizes \(j_\Omega\) for a torus \(j:T\to M\). Then conjugation by \(x\)
  maps the image of the geometric points of \(T\) onto itself. The proof applies
  `DiagramTorsionCoordinate.conjugatesTori_apply` to \(x\) with action \(\sigma\) for one
  inclusion, and to \(x^{-1}\) with action \(\sigma^{-1}\) for the other.

## The steps of the proof

Fix \(Q\), the pinning hypothesis `D.HasPinning`, a geometric point \(x\) of the twisted
centralizer normalizing \(W\) with action \(a\), and \(b\) together with its normalizing point
in \(H\).

1. `exists_action_S`. The centralizer of \(W\) in \(G\) is represented by \(s:S\to G\)
   (`Q.torus.centralizer`, base changed to \(\Omega\) with `torusCentralizer_baseChange`).
   By `exists_isNormalizingPoint_ambient`, the image of \(x\) in \(G\) normalizes \(S\) with
   an action \(\sigma\) compatible with \(a\) along \(W\to S\). The point \(x\) lies in the
   neutral fixed group of the twist (`Q.point.twist.neutral`), and the twist restricts to
   \(\beta\) on \(S\) (`Q.point.restrict`). So `groupHom_comm_of_fixed` gives
   \(\sigma\beta=\beta\sigma\).
2. `exists_action_T`. Put \(w=c\,\sigma\,c^{-1}\) on \(T\). The field `Q.pair.conjG` says that
   conjugation by the image of \(g_0\) carries \(s\) to \(t\) through \(c\). So
   `isNormalizingPoint_transport` shows that \(g_0xg_0^{-1}\), which is `Q.inReference x` by
   `sec_mul` and `sec_inv`, normalizes \(T\) with action \(w\). Along \(W\to T\) the action
   \(w\) is compatible with \(a\) (`restrict_transport`, giving the field `restrict` of
   `DiagramWeylMove`). Further, \(w\) commutes with the restriction \(\alpha\) of \(\theta\)
   to \(T\) (`groupHom_comm_transport` with `Q.intertwine`).
3. `exists_fixed_normalizing`. `D.HasPinning` supplies a split pinning \(p\) of \(G_\Omega\),
   an automorphism \(\theta_p\) of it inducing \(\theta\), and \(c':T_\Omega\cong\)
   `p.torus` compatible with the inclusions. The tameness field of the origin,
   `DiagramTorsion`, gives \(\theta^m=1\) with \(m>0\). The base change of `D.neutral` shows
   that \(J_\Omega\to G_\Omega\) is the neutral fixed group of \(\theta_p\).
   `torus_square_transport` (with `θ.square` and `D.restrict`) identifies the action of
   \(\theta_p\) on `p.torus` with \(\alpha\) through \(c'\). So \(c'wc'^{-1}\) commutes with
   it. The forward direction of `DiagramPinnedNormalizerStatement` then gives a point \(y\) of
   \(J_\Omega\) whose image normalizes `p.torus` with action \(c'wc'^{-1}\). Transporting
   back along \(c'\), the image of \(y\) normalizes \(T\) with action \(w\).
4. `exists_torus_of_center`. Let \(z\) be a geometric point of the center of \(J\). The
   composite \(W\to S\to G\) is fixed by \(\theta\) (`Q.pair.restrict`, `Q.torus.fixed`). Since
   \(W\) is connected, it factors through \(J\)
   (`FixedLeviCentralizerProof.exists_lift_of_isConnectedFixed`). Hence the image of \(z\)
   centralizes \(W\) and lies in \(S\) (`Q.torus.centralizer`). It also commutes with the
   image of \(g_0\), which is a point of \(C\) mapped into \(J\). By
   `DiagramTorsionCoordinate.conjugatesTori_apply` applied to `Q.pair.conjG`, \(c\) sends the
   point of \(S\) to \(g_0zg_0^{-1}=z\). So \(z\) lies in \(T\).
5. `exists_cover_normalizing`. \(\Omega\) is algebraically closed, so the point \(y\) of step 3
   comes from a geometric point \(g\) of \(J\). `IsSimplyConnectedDerivedCover.exists_central_mul_lift`
   writes \(g=z\cdot\pi(x')\) with \(x'\) a geometric point of \(C\) and \(z\) central in
   \(J\). Here \(\pi=i\circ p:C\to J\) is the cover \(p\) of the derived subgroup followed by
   its inclusion \(i\). By step 4, \(z\) lies in \(T\), so it normalizes \(T\)
   with the identity action (`isNormalizingPoint_of_mem`). Hence \(\pi(x')=z^{-1}g\)
   normalizes \(T\) with action \(w\) (`IsNormalizingPoint.inv`, `IsNormalizingPoint.mul`).
6. `exists_torus_factor`. After base change to \(\Omega\), the composite
   \(R\to C\to J\to G\) factors through \(t:T\to G\). Its image on \(\Omega\)-points lies in
   that of \(T\) by the field `D.weyl.torus` of the reference data. \(R_\Omega\) is a smooth
   torus over a separably closed field, so its rational points are dense
   (`hasDenseRationalPoints_of_smooth_of_isSepClosed`). Since \(t_\Omega\) is a closed
   subgroup, `SubgroupFunctor.range_le_of_dense_rationalPoints` gives the inclusion of
   subgroup functors, and `liftOfLE` gives the factorization \(t_R\).
7. `cover_normalizes`. \(R_\Omega\) is a maximal torus of \(C_\Omega\)
   (`isMaximalTorus_baseChange_of_torusCentralizer_eq` with `maximalTorusCentralizer`). It is
   split (`toriAreSplit_of_isSepClosed`), hence maximal split. After base change, \(p\) is a
   central isogeny, \(i\) is a closed immersion and \(J\to G\) is a monomorphism. With the
   factorization of step 6,
   `DerivedCoverNormalizerLift.mem_normalizerPoints` shows that \(x'\), whose image
   normalizes \(T\), normalizes \(R_\Omega\). `range_map_conj` turns this into the
   statement on geometric points of \(R\) required by the field `fixed` of
   `DiagramWeylMove`.

## Assembly

`diagramWeylMove_of_pinnedNormalizer` takes \(w\) from step 2 and builds the
`DiagramWeylMove` with:

- the given \(a\) and \(b\);
- the point \(x'\) of steps 5 and 7 for `fixed`; it normalizes \(R\), and its image in \(G\)
  normalizes \(T\) with action \(w\);
- \(x\) for `centralizer`;
- the given normalizing point of \(b\) for `endoscopic`;
- the compatibility of step 2 for `restrict`.

The equalities `A.action = a` and `A.w' = b` hold by definition. The last conclusion,
that `Q.inReference x` normalizes \(T\) with action \(w\), is step 2.
