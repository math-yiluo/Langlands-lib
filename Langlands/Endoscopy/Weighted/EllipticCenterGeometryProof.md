# The fixed centre diagram at a common elliptic parameter: proof

`Langlands.Endoscopy.Weighted.ellipticCenterGeometry` proves
[`EllipticCenterGeometryStatement`](EllipticCenterGeometry.md) for all based data $D,K,B$, every
group $\Gamma$, every finite-dimensional real inner product space $E$ and every index type
$\Lambda$. The statement connects the real and complex diagrams of J.-L. Waldspurger,
*À propos du lemme fondamental pondéré tordu*, §6.3, pp. 159–169
(`waldspurger-2009-twisted-weighted-fl`, SHA-256
`dd496bd6ad951eae5585496abe3d46ecff353f4ba1888c4400ac5ad39cc9a647`).

The argument is recorded as `ellipticCenterGeometry_of`, which assumes

* `DualTorusPlacementStatement D Γ`: the fixed centre of a placed dual torus lies in the fixed
  centre of every coroot subsystem placed in the same torus;
* `BarredProjectionStatement D K B`: the three surjections (15) and the two products of fixed
  barred centres, under the real spanning condition `BarredProjection.Spans`.

Besides these two statements it uses the theorems `leviCentralizerSpaces`,
`ellipticLiftCenters` (for $D$ and for $B$), `inducedCenterIntersections`, `leviCenterProduct`,
`realDualTorus` and `ellipticParameters`. `ellipticCenterGeometry` applies
`ellipticCenterGeometry_of` to the proofs `dualTorusPlacementStatement D Γ`
(module `Langlands.Endoscopy.Weighted.DualTorusPlacementProof`) and `barredProjection D K B`
(module `Langlands.Endoscopy.Weighted.BarredProjectionProof`). The universe levels `u`, `v`, `w`
of the statement (of $E$, $\Lambda$ and the epsilon index types `Epsilon q` of the elliptic
diagram) stay arbitrary.

## Notation

Fix `X : EllipticDiagram (DualTorus D) (DualTorus B) E Λ`, geometric data
`C : EllipticCenterGeometry D K B Γ X` and `hS : LeviCentralizerSpaces X C.a`. For a subgroup $S$
of a dual torus write $\mathfrak a(S)$ for its real directions `torusDirections` and $S^0$ for its
identity component `dualNeutral`. Write $h$ for `C.h`, $f=i\circ j$ for `C.f`,
$\tau_f$ for `dualProjection C.f` and $a=f^*\circ h$ for `C.a`, where $f^*$ is
`restrictDirections C.f`. Write $F_G,F_M,M',Q_q$ for the twisted `fixedG`, `fixedM`, `M'` and
`induced q`, $Z_\epsilon$ for the fixed centre of $M'_\epsilon$ (`C.Mε.fixed`) and
$Z_{q,l}$ for the fixed centre of $L^\epsilon$ (`C.Z q l`). Write $[L:L\cap K]$ for
`K.relIndex L`.

## Preliminary lemmas

* `restrictDirections_mem_torusDirections_map`: if $v\in\mathfrak a(S)$ then
  $v\circ f\in\mathfrak a(\tau_f(S))$. A character $y$ trivial on $\tau_f(S)$ has $f(y)$ trivial
  on $S$, so $v(f(y))=0$.
* `proj_τ`: every barred projection `(X.proj L).τ` equals $\tau_f$, by `C.proj`, `C.first` and
  `C.second`.
* `map_a`, `map_h_le_iff`, `map_h_eq_iff`: $U\mapsto a(U)$ is $U\mapsto f^*(h(U))$, and since $h$
  is injective, inclusions and equalities of subspaces of $E$ can be tested after applying $h$.
* `M'_le_epsilonBase` and `induced_le_Z`: `DualTorusPlacementStatement` applied to the
  coroot subsystems `C.inLevi` and `C.inAmbient q l` gives $M'\le Z_\epsilon$ and
  $Q_q\le Z_{q,l}$, using `fixM'` and `fixGs` to identify $M'$ and $Q_q$ with the fixed centres of
  the placed groups.
* `twisted_spec` is the twisted branch of `EllipticLiftCentersStatement D Γ` for
  `C.twisted`: $\mathfrak a(F_M)=\mathfrak a(M')$, $F_M^0=M'^0$, $[M':M'\cap M'^0]\ne0$,
  $\mathfrak a(F_G)\le\mathfrak a(Q_q)$, and $[Q_q:Q_q\cap G]\ne0$ exactly when
  $\mathfrak a(F_G)=\mathfrak a(Q_q)$.
* `barred_spec` is the ordinary branch of `EllipticLiftCentersStatement B Γ` for each barred
  family: $\bar G\le \bar Q_p$ and $\bar M'=\bar Q_p\,\bar M$ for every lift $p$.

## Compatibility

`compatible` proves `X.Compatible` from `DualTorusPlacementStatement` and `hS`.

* By `C.ambient`, `C.induced`, `C.levi`, `C.epsilonBase` and `C.epsilon`, the spaces
  $\mathfrak a_G,\mathfrak a_{G[s]},\mathfrak a_M,\mathfrak a_R,\mathfrak a_\epsilon$ are mapped by
  $h$ onto $\mathfrak a(F_G),\mathfrak a(Q_q),\mathfrak a(M'),\mathfrak a(Z_\epsilon),
  \mathfrak a(Z_{q,l})$. Hence `base_le` and `twisted_elliptic` come from `twisted_spec`,
  `gs_le` from $Q_q\le M'$ (`leviCenterProduct` on the standard pair
  `C.twistedLevis.induced q`), `gs_le_eps` from `induced_le_Z` and `m_le` from
  `M'_le_epsilonBase`, all through monotonicity of $\mathfrak a$.
* `l_le`, `eps_le`, `forward_le`, `backward_le`, `section_eq` and `barred_elliptic` are clauses
  of `leviCentralizerSpaces` applied to `hS`; `determines` is `hS.uniqueBar`.
* `base_le_l`, $\mathfrak a_G\le\mathfrak a_L$: by `hS.bar` the space $\mathfrak a_L$ equals its
  centralizer space for all coroots of $B$. Let $x\in\mathfrak a_G$. Then
  $x\in\mathfrak a_{G[s]}\le\mathfrak a_M\le\mathfrak a_R$ at the base lift. Moreover
  $h(x)\in\mathfrak a(F_G)$, so $a(x)\in\mathfrak a(\tau_f(F_G))$. The projection carries $F_G$
  into the barred fixed centre (`(X.proj L).ambient`), which is the barred `G` by
  `C.ordinary L`, and `hS.ambient` identifies $\mathfrak a$ of the latter with $a(\mathfrak a_L)$.
  So $a(x)=a(u)$ for some $u\in\mathfrak a_L$, and every coroot vanishing on $a(\mathfrak a_L)$
  vanishes on $a(x)$. Hence $x$ lies in the centralizer space, that is in $\mathfrak a_L$.

## The barred projection

* `spans`: if $\mathfrak a_M+\mathfrak a_L=\mathfrak a_R$ then `(C.projection L).Spans`. By
  `C.barredBase`, `C.barredSpace`, `C.source`, `twisted_spec` and `C.levi` both sides become
  images under $i^*\circ h$ of $\mathfrak a_R$ and of $\mathfrak a_M+\mathfrak a_L$.
* `centerProduct` proves `X.CenterProduct`. Given the sum condition, `spans` and the last clause
  of `BarredProjectionStatement` give `Rad = Lad ⊔ F.map τad`. Its hypothesis
  $F\le\tau_{ad}^{-1}(R_{ad})$ is `(X.proj L).levi`. The fields `source`, `targetR`, `targetL`
  and `proj` of `C` turn this into the required product.
* `complementary`: with `compatible` and `centerProduct`, `ellipticParameters` shows that a
  nonzero barred determinant `X.dI L` gives $\mathfrak a_M+\mathfrak a_L=\mathfrak a_R$ and
  $\mathfrak a_M\cap\mathfrak a_L=\mathfrak a_G$. The surjections of the statement are then the
  first clause of `BarredProjectionStatement`, applied through `spans`.

## The fixed centre diagram

For a common parameter $x=(q,L)$ put $l=$ `X.forward q L`. `diagram` takes $\tau=\tau_f$,
the twisted centres $G,M,F_G,F_M,M',Q_q$, $\theta$-torus
$(\widehat T^{\hat\theta})^0$ = `dualNeutral D (twistFixed D C.twisted.θ)`,
$M_\epsilon=Z_\epsilon$, $L_\epsilon=Z_{q,l}$, $V=M'^0$, $T_0=Z_\epsilon^0$, $U=Z_{q,l}^0$ and the
barred centres $\bar M,\bar M',\bar G$ and $\bar Q_p$ with $p$ the projected lift. The axioms of
`FixedCenterDiagram` hold as follows.

* `fixedG_le`, `fixedM_le` are fields of the twisted family; `V_le`, `U_le` are `dualNeutral_le`.
* `fixedM_eq` ($F_M=F_G\,M'^0$): `leviCenterProduct` on the standard pair
  `C.twistedLevis.original` gives $F_M=F_G\,F_M^0$, and $F_M^0=M'^0$ by `twisted_spec`.
* `M'_le` is `M'_le_epsilonBase`. `Gs_le` ($Q_q\le Z_{q,l}\cap M'$) combines `induced_le_Z` with
  $Q_q\le M'$.
* `Mε_eq` ($Z_\epsilon=Z_{q,l}\,Z_\epsilon^0$): `leviCenterProduct` on `C.epsilonLevis q l`.
* `T₀_eq`, equation (18) ($Z_\epsilon^0=M'^0\,Z_{q,l}^0$): first `epsilon_sum` shows
  $\mathfrak a_R=\mathfrak a_M+\mathfrak a_\epsilon$. One inclusion is `m_le` and `eps_le`. For
  the other, `complementary` gives $\mathfrak a_R=\mathfrak a_M+\mathfrak a_L$, and
  $\mathfrak a_L\le\mathfrak a_\epsilon$ by `forward_le`. The three groups are torus kernels by
  `leviCenterProduct`, so by `realDualTorus D D` each identity component is the real subtorus of
  its directions and the real subtorus of a sum is the product. Applying $h$ to
  $\mathfrak a_R=\mathfrak a_M+\mathfrak a_\epsilon$ finishes the proof.
* `M_inter`, `G_inter`, `Gs_inter` are the three intersections of
  `InducedCenterIntersectionsStatement` for the twisted induction.
* `barL_le` and `barH_eq` come from `barred_spec`.
* `barR_eq` ($\bar M=\bar G\,\tau_f(M'^0)$, the lemma `barR_eq`): the second clause of
  `BarredProjectionStatement`, applied through `spans` and `complementary`, gives
  $R_{ad}=L_{ad}\,\tau_{ad}(F^0)$. Here $F^0=F_M^0=M'^0$ by `twisted_spec`, and
  `C.ordinary` identifies the barred `M` and `G` with their fixed centres.
* `τ_fixedG` is `(X.proj L).ambient`, rewritten by `C.ordinary` and `proj_τ`.
* `τ_U` (`neutral_Z_le`, $\tau_f(Z_{q,l}^0)\le\bar Q_p$): by `realDualTorus D B`,
  $Z_{q,l}^0$ is the real subtorus of $\mathfrak a(Z_{q,l})=h(\mathfrak a_\epsilon)$, and its
  image under $\tau_f$ is the real subtorus of $a(\mathfrak a_\epsilon)$. Next `hS.induced`
  identifies $a(\mathfrak a_\epsilon)$ with $\mathfrak a(\bar Q_p)$. Since $\bar Q_p$ is a torus
  kernel (`hS.diagonalInduced`), `realDualTorus B B` identifies this real subtorus with
  $\bar Q_p^0\le\bar Q_p$.

`realizes_diagram` checks `C.Realizes x (C.diagram … x)`. All identifications of
`RealizesCenters` hold by definition, except the projection, which is `proj_τ`, and the equality
of the barred ambient and fixed ambient centres, which is `C.ordinary`. The fields `projection`,
`theta`, `epsilon`, `V`, `T₀` and `U` of `Realizes` hold by definition. `finiteV` is
$[M':M'\cap M'^0]\ne0$ from `twisted_spec`. `finiteU` is `relIndex_dualNeutral_ne_zero` for
the torus kernel $Z_{q,l}$.

## Assembly

`ellipticCenterGeometry_of` returns `compatible`, `centerProduct`, the surjections and the
family `diagram` with `realizes_diagram`.
