# Elliptic configurations around a fixed maximal torus of the dual group

The module `Langlands.Stabilization.Ordinary.EllipticConfigurations` carries out the two finiteness
steps of the [reduction of the finiteness of $\mathcal E_{\mathrm{ell}}(G,V)$](EllipticFinitenessReduction.md):
for a fixed maximal torus $\hat T$ of $\hat G$, it attaches to every elliptic datum $(\mathcal H,s)$
with $s\in\hat T$ (a *configuration*) an invariant, shows that the invariant determines
$\mathcal H$ and determines $s$ up to $Z(\hat G)$, and shows that only finitely many invariants
occur. The [assembly](EllipticFinitenessReductionProof.md) conjugates every datum of
$\mathcal E_{\mathrm{ell}}(G,V)$ into such a configuration. All declarations are in the namespace
`Langlands.Stabilization.Ordinary.EllipticTorus`; the setting is a global setting `S : Setting F`
over a number field $F$ ([page](../../Endoscopy/Global/Setting.md)), with $\hat G$ = `S.dual` inside
$\mathrm{GL}_n(\mathbb C)$ and ${}^LG$ = `S.L.group` inside $\mathrm{GL}_n(\mathbb C)\times W$.

## Frames, pre-configurations and configurations

* `TorusFrame S` is a subgroup $\hat T\le\hat G$ diagonalized by a matrix $p$ in the sense of
  `IsTorusData` ([page](EllipticTorusWeights.md)) and equal to its own centralizer in $\hat G$
  (`TorusFrame.mem_T_of_commute`). By `mem_N_of_centralizes` and `normalizerMonoidHom_eq_one`, an
  element centralizing $\hat T$ normalizes it and induces the identity automorphism. The instance
  `TorusFrame.commGroup` records that $\hat T$ is commutative.
* `dualOf 𝒢` is the preimage of the subgroup $\mathcal H$ (denoted `𝒢` in Lean) under
  $g\mapsto(g,1)$ from $\mathrm{GL}_n(\mathbb C)$ to $\mathrm{GL}_n(\mathbb C)\times W$.
  When $\mathcal H\le{}^LG$, as guaranteed by `IsPreConfig.le`, this preimage identifies
  with $\mathcal H\cap\hat G$.
* `IsPreConfig V 𝒢 s σ` lists properties of an elliptic global datum $(\mathcal H,s)$ unramified
  outside $V$ (`Langlands.Endoscopy.Data.EndoscopicDatum`, `IsElliptic`,
  `Langlands.Endoscopy.Global.Setting.IsUnramifiedOutside`;
  [Data/Basic](../../Endoscopy/Data/Basic.md), [EllipticData](../../Endoscopy/Global/EllipticData.md)),
  in a form preserved by conjugation under $\hat G$: $\mathcal H\le{}^LG$;
  $\mathcal H\cap\hat G=\mathrm{Cent}(s,\hat G)^0$; $\mathcal H\cap\hat G$ is Zariski closed and
  connected; $\mathcal H$ meets every fibre over $W$; $s\,u_1s^{-1}u_1^{-1}\in Z(\hat G)$ for
  $u\in\mathcal H$; ellipticity; unramifiedness at the finite places outside $V$. It also involves a
  continuous homomorphism $\sigma:\mathrm{Gal}(\bar F/F)\to\mathrm{GL}_n(\mathbb C)$ such that, over
  every $w\in W$ whose projection lies in the kernel of $\sigma$, $\mathcal H$ contains an element
  centralizing $\mathcal H\cap\hat G$ (field `fibre`). For a datum with a realization, $\sigma$ is a
  continuous section of the Galois form of the L-group of the realizing group.
* `IsConfig Θ V 𝒢 s σ` adds $s\in\hat T$.

`IsConfig.T_le` and `IsConfig.isMaximal` show that $\hat T$ is a maximal torus of
$\mathcal H\cap\hat G$: $\hat T$ is connected (`IsTorusData.mem_connectedComponentIn`) and commutes
with $s$, so it lies in $\mathrm{Cent}(s,\hat G)^0$.

## The invariant

* `gammaBar Θ 𝒢 σ` is the subgroup of pairs $(\tau,\omega)\in\mathrm{Gal}(\bar F/F)\times\mathrm{Aut}(\hat T)$
  such that some $u\in\mathcal H$ normalizing $\hat T$ induces $\omega$ on $\hat T$ and lies over
  some $w\in W$ whose projection has the same image under $\sigma$ as $\tau$.
* `weightRel Θ s` is the set of index pairs $(i,j)$ with equal weights of $s$
  ($\mathrm{weight}(s)_i=\mathrm{weight}(s)_j$, the diagonal entries of $psp^{-1}$).
* `supportPairs Θ` is the set of index pairs at which some $g\in\hat G$ has $(pgp^{-1})_{ij}\neq0$,
  and `weightRatio Θ s` is the function
  $(i,j)\mapsto\mathrm{weight}(s)_i/\mathrm{weight}(s)_j$ on it.
* `invariant Θ 𝒢 s σ` is the triple of these three.

## The invariant determines the configuration

`IsConfig.eq_of_invariant_eq` assumes `MatrixMaximalTorusConjugacyStatement`
([page](../StandardModel/MatrixTorusConjugacy.md)) and proves: if two configurations around the same
frame have equal invariants, then their groups are equal and their elements $s$, $s'$ satisfy
$s=zs'$ with $z\in Z(\hat G)$. The proof:

1. `centSet_eq`, `dualOf_eq`: by `IsTorusData.commute_iff`, `weightRel` determines the centralizer of
   $s$ in $\hat G$, hence $\mathcal H\cap\hat G$.
2. `exists_normalizer`: for $u\in\mathcal H$, the tori $\hat T$ and $u_1\hat Tu_1^{-1}$ are maximal
   tori of $\mathcal H\cap\hat G$ (conjugation by $u_1$ preserves it, `map_conj_dualOf`), so by the
   conjugacy hypothesis some $h\in\mathcal H\cap\hat G$ has $hu_1$ normalizing $\hat T$.
   `mem_gammaBar_of` records the resulting element of `gammaBar`.
3. `mem_of_gammaBar`: conversely, let $u\in{}^LG$ and $h\in\mathcal H\cap\hat G$ with $hu_1$
   normalizing $\hat T$ and the corresponding pair in `gammaBar`, witnessed by $u'\in\mathcal H$.
   The field `fibre` gives $g$ with $(g,u_2u_2'^{-1})\in\mathcal H$ centralizing
   $\mathcal H\cap\hat G$. Then $hu_1u_1'^{-1}g^{-1}$ lies in $\hat G$ and commutes with $\hat T$,
   hence lies in $\hat T\subseteq\mathcal H$, and therefore $u\in\mathcal H$.
4. `le_of_invariant` combines 1–3 into $\mathcal H\le\mathcal H'$; `exists_center_of_weightRatio`
   shows that $ss'^{-1}\in\hat T$ commutes with $\hat G$ when the weight ratios agree, by
   `IsTorusData.commute_iff`.

## Finitely many invariants

`finite_invariants` assumes `MatrixMaximalTorusConjugacyStatement`,
`UnramifiedOpenSubgroupsFiniteStatement` ([page](UnramifiedOpenSubgroups.md)) and
`DenseInertiaOutside S V` ([page](EllipticFiniteness.md)), and proves that the invariants of the
configurations around a fixed frame form a finite set. The first component ranges over the finite
set of sets of index pairs. For the others:

* *A uniform exponent for $s$.* `IsConfig.pow_mem_center` proves
  $s^{K\cdot N!}\in Z(\hat G)$, where $N$ is the number of automorphisms of $\hat T$ induced by its
  normalizer and $K$ comes from `IsTorusData.exists_pow_mem_connectedComponentIn_uniform`; neither
  depends on the configuration. Let $A$ be the group `autGroup` of automorphisms $\omega$ occurring
  in `gammaBar`, and $\mathrm{Nm}=\prod_{\omega\in A}\omega(s)\in\hat T$. Each $\omega(s)s^{-1}$ lies
  in $Z(\hat G)$ by the field `cocycle`, so $\mathrm{Nm}\cdot s^{-|A|}\in Z(\hat G)$. For
  $u\in\mathcal H$, step 2 above gives $h\in\mathcal H\cap\hat G$ such that $hu_1$ normalizes
  $\hat T$ through an element of $A$; it fixes $\mathrm{Nm}$, since that element permutes the
  factors. Also $h$ commutes with $\mathrm{Nm}=(\mathrm{Nm}\cdot s^{-|A|})\,s^{|A|}$, because $s$
  commutes with $\mathcal H\cap\hat G$. So $u_1$ commutes with $\mathrm{Nm}$. Therefore
  $\mathrm{Nm}$ lies in the set
  `weightEqSet` of elements of $\hat T$ whose weights agree along the nonzero entries of the
  $pu_1p^{-1}$. That set consists of elements commuting with $\mathcal H$, so
  $\mathrm{Nm}^K$ lies in the identity component of the centralizer of $\mathcal H$ in
  $\mathcal H\cap\hat G$, which lies in $Z(\hat G)$ by ellipticity. Hence $s^{|A|K}\in Z(\hat G)$,
  and $|A|$ divides $N!$. Then `weightRatio_pow` shows that every weight ratio is a
  $(KN!)$-th root of unity, and `finite_weightRatio` shows that finitely many such functions exist.
* *The Galois part of `gammaBar`.* `galoisKernel Θ 𝒢 σ` is the subgroup of $\tau$ with
  $(\tau,1)\in$ `gammaBar`. It contains $\ker\sigma$ (`ker_le_galoisKernel`), so it is open
  (`isOpen_galoisKernel`, from the continuity of $\sigma$ and
  `Langlands.Stabilization.Elliptic.exists_openSubgroup_le_ker`, [page](../Elliptic/OpenKernel.md)).
  Every $\gamma$ occurs as a first coordinate in `gammaBar` (`exists_mem_gammaBar`, by density of the
  image of $W$ and the field `split`), so `galoisKernel` is normal (`normal_galoisKernel`) and has
  index at most $N$ (`exists_injective`, `index_le`, `finite_quotient`). It contains the images of
  the inertia groups at the finite places outside $V$ (`inertia_le`). The field `unramified` gives
  this on the images of the Weil inertia groups, and `DenseInertiaOutside.subset_of_isClosed`
  extends it to inertia, since the preimage of the open subgroup `galoisKernel` is closed.
* `finite_gammaBar` uses `UnramifiedOpenSubgroupsFiniteStatement` to obtain finitely many
  possibilities for $U=$ `galoisKernel`. Let $\Omega\le\mathrm{Aut}(\hat T)$ be the image of
  the normalizer of $\hat T$ in $\mathrm{GL}_n(\mathbb C)$ acting by conjugation on $\hat T$.
  This image is finite by `IsTorusData.finite_range_normalizerMonoidHom`. For fixed $U$, the
  map $(\gamma,\omega)\mapsto(\gamma U,\omega)$ sends `gammaBar` into the finite set
  $(\mathrm{Gal}(\bar F/F)/U)\times\Omega$ by `snd_mem_range`. There are only finitely many
  subsets of this set. By `mem_of_mem_galoisKernel`, `gammaBar` is the full preimage of its
  image, so only finitely many such subgroups occur.

## Mathematical origin

The argument follows the standard proof of the finiteness of $\mathcal E_{\mathrm{ell}}(G,V)$ used by
Arthur, *A stable trace formula I. General expansions*, §4, pp. 57–58, and by Mœglin and Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, Préface, p. xxvi, as outlined on the
[statement page](EllipticFinitenessReduction.md). The invariant used here, and the recovery of
$\mathcal H$ from it in step 3, are formulated for the matrix model of the L-group used in this
Library.
