# Fixed centres in unitary base change: proof

The module `Langlands.Stabilization.Coefficient.UnitaryOneCentresProof` proves
[`UnitaryOneCentresStatement`](UnitaryOneCentres.md) as the theorem
`Langlands.Stabilization.Coefficient.unitaryOneCentres`. Its auxiliary results live in the
namespace `Langlands.Stabilization.Coefficient.UnitaryOneCentres`.

Throughout, $E/F$ is a quadratic extension, $\Gamma=\operatorname{Gal}(\bar F/F)$ and
$\Gamma_E\subset\Gamma$ is the fixing subgroup of $E$, of index two. The realization $R$
satisfies `IsUnitaryOne` from [UnitaryOneDatum](UnitaryOneDatum.md), and the proof uses only
its two conditions:

- the base extension consists of the pairs $(\operatorname{diag}(x,y)\,\ell(\sigma),\sigma)$,
  where $\operatorname{diag}(x,y)$ is `unitaryPair x y` and $\ell(\sigma)$ is `unitaryLift E σ`:
  $1$ for $\sigma\in\Gamma_E$ and the swap $w=$ `Doubling.swap 1` otherwise;
- the involution is $\theta(g)=w\,(g^{-1})^{\mathsf T}\,w$.

The proof does not use [`UnitaryOneDatumStatement`](UnitaryOneDatum.md). The doubled
groups are those of [Doubling](../../Endoscopy/Data/Doubling.md): $\operatorname{graph}_\theta(g)$
is the block diagonal matrix of $g$ and $\theta(g)$. It is injective (`Doubling.graph_injective`).
Conjugation by the block swap `Doubling.swap 2`, which is the twist of the ambient L-group,
sends $\operatorname{graph}_\theta(g)$ to $\operatorname{graph}_\theta(\theta g)$
(`Doubling.graph_conj`). We write $(x,y)$ for $\operatorname{graph}_\theta(\operatorname{diag}(x,y))$,
as the statement does.

## Two by two matrices

- `pairHom` is the homomorphism $(x,y)\mapsto\operatorname{diag}(x,y)$. It is injective and
  continuous.
- `swap_conj_pair`: $w\operatorname{diag}(x,y)w^{-1}=\operatorname{diag}(y,x)$. Hence
  `swap_comm_iff`: $\operatorname{diag}(x,y)$ commutes with $w$ if and only if $x=y$.
- `theta_pair` and `theta_swap`: from the formula for $\theta$, an entrywise computation gives
  $\theta(\operatorname{diag}(x,y))=\operatorname{diag}(y^{-1},x^{-1})$ and $\theta(w)=w$.
- `theta_fixed_iff`: so $\theta$ fixes $\operatorname{diag}(x,y)$ exactly when $y=x^{-1}$.
- `eq_one_or_neg_one_of_inv_eq`: a unit $t$ with $t^{-1}=t$ is $\pm1$.

## The dual groups and their centres

- `mem_L_group_iff`: by `Doubling.mem_extension` and the first condition, $(h,\sigma)$ lies in
  the ambient L-group if and only if
  $h=\operatorname{graph}_\theta(\operatorname{diag}(x,y)\,\ell(\sigma))$ for some $x,y$.
- `mem_dual_iff`: since $\ell(1)=1$, the ambient dual group is the image of
  `amb`, $(x,y)\mapsto(x,y)$. This map is an injective continuous homomorphism. Its entries
  $(0,0)$ and $(1,1)$ are $x$ and $y$ (`amb_val_zero`, `amb_val_one`).
- `center_eq_dual`: the image of the commutative group $(\mathbb C^\times)^2$ is commutative,
  so the centre of the ambient L-group equals its dual group. `dual_comm` records the
  commutativity.
- `mem_Ddual_iff`: by the field `fixed` of the realization, the endoscopic dual group consists
  of the $\operatorname{graph}_\theta(g)$ with $g$ in the base over $1$ and $\theta g=g$. By
  `theta_fixed_iff` it is the image of `endo`, $t\mapsto(t,t^{-1})$.
- `centreH_eq`: it lies in the commutative ambient dual group, so it equals its centre.

## The fixed centres

Since $\Gamma_E$ has index two, some $\sigma\notin\Gamma_E$ exists (`exists_not_mem`). Then
$(w,\sigma)$ lies in the base and $\theta(w)=w$, so $(\operatorname{graph}_\theta(w),\sigma)$
lies in the endoscopic L-group (`swap_mem_base`, `swap_mem_D`).

- `mem_fixedG_iff`: the fixed ambient centre consists of the $(x,x)$. An element $(x,y)$ of it
  commutes with $(\operatorname{graph}_\theta(w),\sigma)$. Comparing first components and using
  the injectivity of $\operatorname{graph}_\theta$ (`graph_comm_iff`), $\operatorname{diag}(x,y)$
  commutes with $w$, so $x=y$. Conversely, $\operatorname{diag}(x,x)$ commutes with every
  $\operatorname{diag}(a,b)\,\ell(\sigma)$, so $(x,x)$ commutes with the whole L-group.
- `mem_fixedH_iff'`: the same argument applied to $(t,t^{-1})$ gives $t^{-1}=t$. Conversely
  $(t,t)$ with $t^{-1}=t$ lies in the endoscopic dual group and in the fixed ambient centre,
  hence commutes with the endoscopic L-group, which is contained in the ambient one.
- `pm_iff` and `mem_fixedH_iff`: with `eq_one_or_neg_one_of_inv_eq`, the fixed endoscopic
  centre is $\{(1,1),(-1,-1)\}$.

## The conditions of SimpleGeometry

`simpleGeometry` collects the conditions of [SimpleGeometry](SimpleTwist.md).

- `isElliptic`: the connected component of $1$ in the fixed endoscopic centre lies in the
  endoscopic dual group, which lies in the ambient dual group, which is the centre.
- `fixedG_connected`: the fixed ambient centre is the image of the connected group
  $\mathbb C^\times$ under the continuous map $x\mapsto(x,x)$ (`fixedG_coe`), so it is
  connected. By `neutral_eq_self`, a connected subgroup is its own neutral component
  (`neutral_fixedG`).
- `mem_kappaG_iff`: $\kappa_G$ consists of the $(x,x)$ that commute with the twist. Conjugation
  by the twist sends $(x,x)$ to $\operatorname{graph}_\theta(\operatorname{diag}(x^{-1},x^{-1}))$,
  so the condition is $x^{-1}=x$ (`swap2_comm_iff`). Hence $\kappa_G$ equals the fixed
  endoscopic centre.
- `mem_overlap_iff`: $(x,x)=(t,t^{-1})$ forces $x=t$ and $t^{-1}=t$. Hence the intersection of
  the neutral component of the fixed ambient centre with the endoscopic centre also equals the
  fixed endoscopic centre.
- `fixedG_le_aut`: an element $g=(x,x)$ of the fixed ambient centre centralizes the ambient
  L-group, hence the endoscopic one, so it normalizes the endoscopic L-group. The endoscopic
  element is the twist (field `element`), and $g\,s\,g^{-1}=g^2 s$ with $g^2$ in the centre
  (`swap_graph_inv`, `graph_conj_swap`).
- `dual_le_sup`: choose $r$ with $r^2=xy$ (`exists_sqrt`, as $\mathbb C$ is algebraically
  closed). Then $(x,y)=(xr^{-1},(xr^{-1})^{-1})\cdot(r,r)$, a product of an element of the
  endoscopic dual group and one of the fixed ambient centre.
- `aut_eq` and `aut_eq_dual`: so the automorphism group equals the product of the endoscopic
  dual group and the fixed ambient centre, and both equal the ambient dual group.
- `outKernel_eq`: every element of the automorphism group acts trivially in the outer quotient.
  Take the inner element $1$: the ambient dual group is commutative, so conjugation fixes each
  element of the endoscopic dual group.
- `aut_connected`, `centralLifts_connected`: the automorphism group and the central lifts
  (the centre meets the automorphism group) both equal the ambient dual group as sets. That
  group is connected by the field `connected` of the L-group. The quotients `AutModDual` and
  `centralQuotient` are continuous surjective images, hence connected
  (`autModDual_connected`, `centralQuotient_connected`).

## The character modules

- `swapRep`: the representation of $\Gamma$ on $\mathbb Z^2$, trivial on $\Gamma_E$ and
  $(m,n)\mapsto(n,m)$ otherwise. It is multiplicative by `Subgroup.mul_mem_iff_of_index_two`,
  and its kernel is $\Gamma_E$ (`swapRep_ker`).
- `signRep`: the representation on $\mathbb Z$, trivial on $\Gamma_E$ and $-1$ otherwise, with
  kernel $\Gamma_E$ (`signRep_ker`).
- `charEval`: the multiplicative equivalence
  $(\mathbb C^\times)^2\simeq\operatorname{Hom}(\mathbb Z^2,\mathbb C^\times)$ sending $(x,y)$ to
  $(m,n)\mapsto x^m y^n$.
- `centerCoords`: the inverse of `amb` on the centre. Its two coordinates are the entries
  $(0,0)$ and $(1,1)$ (`centerCoords_fst`, `centerCoords_snd`), so it is continuous.
- `ambientEval` is `charEval` after `centerCoords`. It is inducing
  (`isInducing_ambientEval`) because the continuous map
  $\varphi\mapsto(\varphi(1,0),\varphi(0,1))$, followed by `amb`, is a left inverse.
- `amb_conj`: conjugation by an element of the ambient L-group over $\sigma$ fixes $(x,y)$ for
  $\sigma\in\Gamma_E$ and sends it to $(y,x)$ otherwise. This matches `swapRep`, which gives the
  action condition of `ambientModel`. The representation is smooth because its kernel
  $\Gamma_E$ is open.
- `centreHCoords`: the coordinate $t$ of $z=(t,t^{-1})$ in the endoscopic centre. It is the
  entry $(0,0)$ of $z$ (`centreHCoords_val`), and its inverse is the entry $(1,1)$; hence it
  is continuous. `endoEval` sends $z$ to $m\mapsto t^m$ and is inducing
  (`isInducing_endoEval`).
- `endoModel`: an element of the endoscopic L-group over $\sigma$ acts on $(t,t^{-1})$
  trivially for $\sigma\in\Gamma_E$ and by inversion otherwise, matching `signRep`.

## The global realization

`globalData` takes the identity of $\Gamma$ as projection, with trivial cocycle, the models
`ambientModel` and `endoModel`, the pullback `pullEquiv` $(m,n)\mapsto(-n,-m)$, and
$\theta=-1$ on the split lattice.

- `twist_exists`: by `Doubling.graph_conj` and `theta_pair`, conjugation by the twist sends
  $(x,y)$ to $(y^{-1},x^{-1})$ (`twist_conj_graph`). The character $(m,n)$ takes the value
  $y^{-m}x^{-n}$ there, which is the value of $(-n,-m)$ at $(x,y)$.
- The split lattice is the module of coinvariants of `swapRep` modulo torsion; `ambSplit` is
  the map from $\mathbb Z^2$, which is surjective. Applying an element outside $\Gamma_E$ shows
  that $(m,n)$ and $(n,m)$ have the same image (`ambSplit_swap`), hence $(m,n)$ and $(m+n,0)$
  do (`ambSplit_eq`).
- `sumMap`, $(m,n)\mapsto m+n$, is invariant under `swapRep` (`sumMap_comp`). It factors
  through the coinvariants (`coLift`) and kills torsion because $\mathbb Z$ is torsion free
  (`torsion_le_ker`), which gives `uMap` on the split lattice.
- `splitEquiv`: `uMap` is an isomorphism with inverse $k\mapsto k\cdot[(1,0)]$, by
  `ambSplit_eq`. By construction the image of $(m,n)$ has coordinate $m+n$
  (`splitEquiv_ambSplit`).
- `descends`: $-[(m,n)]=[(-n,-m)]$, since $[(n,m)]=[(m,n)]$.
- `neg_semisimple`: for $\theta=-1$ the map $d=\theta-1$ is multiplication by $-2$. If
  $d(dx)=0$ then $4\,u(x)=0$ in $\mathbb Z$ for the isomorphism $u$, so $x=0$ and $dx=0$.

## The theorem

`unitaryOneCentres` fixes $E$ of degree two. It is finite dimensional, its fixing subgroup has
index two by `IntermediateField.finrank_eq_fixingSubgroup_index` and is open by
`IntermediateField.fixingSubgroup_isOpen`. The conditions of `UnitaryOneCoordinates` hold
with the identity maps of $\mathbb Z^2$ and $\mathbb Z$ as coordinates:

- the projection is the identity, and the kernels are $\Gamma_E$ by `swapRep_ker` and
  `signRep_ker`;
- the characters $(1,0)$ and $(0,1)$ evaluate to the entries $(0,0)$ and $(1,1)$, and the
  character $1$ of the endoscopic centre to the entry $(0,0)$;
- outside $\Gamma_E$ the actions are $(m,n)\mapsto(n,m)$ and negation;
- the pullback is $(m,n)\mapsto(-n,-m)$, and `splitEquiv` gives the coordinate $m+n$.

The remaining conclusions are `simpleGeometry`, `center_eq_dual`, `centreH_eq`,
`mem_fixedG_iff` and `mem_fixedH_iff`.

## Sources

The mathematics follows the source cited for the statement in
[UnitaryOneCentres](UnitaryOneCentres.md): Mok, *Endoscopic classification of representations
of quasi-split unitary groups* (`mok-1206-0882-v5`), arXiv v5, §2.1 pp. 7–9, (2.1.2) and
(2.1.9), for the embedding and the dual action, and §4.2 pp. 89–90 for the groups entering
(4.2.4)–(4.2.5). The computations themselves are direct matrix computations in the diagonal
coordinates of this model.
