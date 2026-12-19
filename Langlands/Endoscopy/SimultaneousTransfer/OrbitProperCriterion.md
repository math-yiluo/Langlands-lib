# A properness criterion for orbit maps on coset spaces

Let $A$ be a group and $B$ a twisted space for $A$ with underlying set $X$
(`Langlands.Endoscopy.TwistedSpace`), with conjugation
$\operatorname{conj}(x,p)=x^{-1}p\,x$ written in the right-action convention of
[TwistedSpace](../TwistedSpace.md). For $p\in X$ let $C=Z_A(p)$ be the stabilizer
`B.centralizer p` and $H\le C$ a subgroup. `cosetOrbit B p h` is the map
$H\backslash A\to X$, $Hx\mapsto x^{-1}p\,x$ ([OrbitRestriction](OrbitRestriction.md)).

## Group-theoretic lemmas

In the namespace `Langlands.Endoscopy.SimultaneousTransfer.TwistedSpace`:

- `conj_one`: $\operatorname{conj}(1,p)=p$;
- `conj_inv_conj`: $\operatorname{conj}(x^{-1},\operatorname{conj}(x,p))=p$;
- `conj_injective`: each $\operatorname{conj}(x,\cdot)$ is injective;
- `conj_eq_conj_iff`: $\operatorname{conj}(z,p)=\operatorname{conj}(x,p)$ if and
  only if $zx^{-1}\in C$.

All follow from `conj_mul`, $\operatorname{conj}(xy,p)=\operatorname{conj}(y,\operatorname{conj}(x,p))$.

## Topology

Assume $A$ is a topological group and $B$ is topological (`IsTopological`: both
actions are jointly continuous).

- `continuous_conj`: $(x,p)\mapsto \operatorname{conj}(x,p)$ is continuous.
- `isOpenMap_conj_rangeFactorization`: if $A$ is σ-compact, $X$ is Hausdorff and
  locally compact, and the orbit $R=\{\operatorname{conj}(x,p)\}$ is closed in
  $X$, then $x\mapsto \operatorname{conj}(x,p)$ is an open map from $A$ onto $R$
  with the subspace topology.

  Proof: $a\cdot y=\operatorname{conj}(a^{-1},y)$ is a continuous transitive
  action of $A$ on $R$. As a closed subspace of a locally compact Hausdorff
  space, $R$ is locally compact Hausdorff, hence a Baire space. The open
  mapping theorem for orbits of σ-compact groups (Mathlib's
  `isOpenMap_smul_of_sigmaCompact`) makes $a\mapsto a\cdot p$ open. The orbit
  map is this map composed with inversion, which is a homeomorphism.

## The criterion

`isProperMap_cosetOrbit_of_isClosed`: let $A$ be σ-compact and $X$ Hausdorff and
locally compact. Suppose the orbit of $p$ is closed in $X$ and $H$ has finite
index in $C$ (`Finite` of the coset space of `H.subgroupOf C`). Then
`cosetOrbit B p h` is a proper map.

Proof. By Mathlib's `isProperMap_iff_isClosedMap_and_compact_fibers` there are
three things to check.

1. *Continuity.* The orbit map $f(x)=\operatorname{conj}(x,p)$ is continuous
   and the coset projection is a quotient map.
2. *Closed map.* Let $K\subseteq H\backslash A$ be closed and $S\subseteq A$ its
   preimage. $S$ is closed and left $H$-invariant. Choose representatives
   $c_q\in C$ of the finitely many cosets $q\in (H\cap C)\backslash C$ and set
   $T=\bigcup_q c_q^{-1}S$. This is a finite union of closed sets, so $T$ is
   closed. Since $H$-invariance of $S$ makes $c^{-1}S$ depend only on the coset
   $Hc$, $T=\bigcup_{c\in C}c^{-1}S$. Therefore $T$ contains $S$, has the same
   image as $S$ under $f$, and is saturated for $f$: if $f(b)=f(a)$ with $a\in T$
   then $b\in T$, because $ba^{-1}\in C$. The image of $K$ is
   $f(S)=f(T)$. By saturation and surjectivity onto $R$, the complement of
   $f(T)$ in $R$ is $f(A\setminus T)$, which is open by the open mapping step.
   So $f(T)$ is closed in $R$, and hence in $X$ because $R$ is closed.
3. *Compact fibres.* If $Hx_0$ lies in the fibre over a point, every $Hb$ in
   that fibre satisfies $bx_0^{-1}\in C$. So the fibre lies in the image of the
   finite set of representatives under $c\mapsto H c x_0$. It is finite and
   hence compact.

This criterion is the topological part of the argument for Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, I.4.11(i): there the
closed orbit is a rational semisimple twisted class, $H$ is the group of
rational points of the identity component of the centralizer, and its finite
index in $C$ comes from the finiteness of the component group.
