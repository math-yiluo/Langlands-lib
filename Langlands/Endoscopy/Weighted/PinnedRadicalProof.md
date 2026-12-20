# Discreteness of the Lie module and triviality of radical cocycles

`Langlands.Endoscopy.Weighted.PinnedRadicalProof.pinnedRadicalStatement`
proves [`PinnedRadicalStatement`](PinnedRadical.md). Throughout, $K$ is a
separable closure of $F$, so $K/F$ is Galois and algebraic and
$\Gamma=\operatorname{Gal}(K/F)$ carries the Krull topology. $M/F$ is an
affine group scheme locally of finite type, and $P$ is Galois pinning data
whose split pinning $p$ over $K$ is preserved by every $\sigma\in\Gamma$.

## Local constancy of Galois orbits on the Lie module

A vector $x$ of `lieKernel M K` is a point of $M$ with values in the dual
numbers $K[\varepsilon]$. With $M=\operatorname{Spec}A$ and $A$ of finite
type over $F$, it is determined by its coordinate map
$A\to K[\varepsilon]$ (`GaloisPoint.coordinates`).

* `exists_finite_fixing_dualNumber`: let $E$ be generated over $F$ by
  both components of the images of a finite set of generators of $A$.
  Then $E/F$ is finite, since $K/F$ is algebraic. Every $\sigma$ fixing
  $E$ fixes the coordinate map on the generators, and so on all of $A$.
* `coordinates_affineMap` states that coordinates are natural in the
  coefficient algebra. `smul_eq_of_coordinates` uses it to show the
  following. The action of $\sigma$ on the Lie module is the map of
  points induced by $\sigma$ on dual-number coefficients. So $\sigma$
  fixes $x$ when it fixes the coordinates of $x$.
* `orbit_isLocallyConstant` is a statement about any action of $\Gamma$
  on a set. Suppose a point is fixed by the fixing subgroup of a finite
  intermediate field. Then its stabilizer is a neighbourhood of $1$
  (`krullTopology_mem_nhds_one_iff`). Translating by $\sigma^{-1}$ shows
  that the orbit map is constant near every $\sigma$.

`lie_isLocallyConstant` combines the three steps and gives the first
assertion.

## A rational form of the positive radical

* `smooth_of_pinning`: the base change $M_K$ is connected reductive,
  hence smooth. Since $\operatorname{Spec}K\to\operatorname{Spec}F$ is
  fpqc (`fieldExtension_fpqc`), $M$ is smooth over $F$
  (`smooth_of_baseChange`).
* `principalGm` is the principal cocharacter $\rho^\vee$, the sum of the
  positive coroots (`Ngo.principalCocharacter`), viewed in $M_K$ through
  the torus of $p$.
* `galoisRepresentation_principalCocharacter`: let $\sigma$ preserve the
  pinning. The induced automorphism of the root datum permutes the
  indices by `indexEquiv`. It preserves positivity
  (`isPos_indexEquiv_iff_of_based`) and sends the coroot with index $i$
  to the coroot with the permuted index
  (`IsRootDatumOf.galoisRootIndexEquiv_coroot`). Reindexing the sum shows
  that the Galois action on the cocharacter lattice fixes $\rho^\vee$.
* `unipotent_principalGm`: the contracting subgroup of a cocharacter of
  the maximal split torus is determined by which relative roots pair
  positively with it (`relativeRootSignInclusions`). Since
  $\langle\alpha,\rho^\vee\rangle=2\,\mathrm{ht}(\alpha)$
  (`Ngo.pairing_principalCocharacter`), these roots are the positive
  roots, as for `SplitPinning.positiveGm`. So $\rho^\vee$ and the
  positive cocharacter of $p$ have the same contracting subgroup.
* `isInvariant_principalGm`: transport of cocharacters is natural along
  the torus inclusion (`transportCocharacter_naturality`). The Galois
  transport of $\rho^\vee$ is therefore the cocharacter $\sigma(\rho^\vee)$,
  which equals $\rho^\vee$. Thus `principalGm` satisfies
  `GaloisCocharacterDescent.IsInvariant`.
* `descendedGm` is the cocharacter $\lambda:\mathbb G_m\to M$ over $F$
  given by `InfiniteGaloisCocharacterDescent.descend`. Its base change is
  `principalGm` (`InfiniteGaloisCocharacterDescent.baseChange_descend`).
* `baseChange_unipotent_descendedGm`: contracting subgroups commute with
  base change (`Dynamic.unipotent_baseChange`). So the base change of
  $U(\lambda)$ is the contracting subgroup of `SplitPinning.positiveGm`,
  whose points are `kostantUPlus`.
* `mem_kostantUPlus_iff`: for $g\in M(K)$, the corresponding $K$-point of
  $M_K$ lies in `kostantUPlus p` exactly when $g\in U(\lambda)(K)$. The
  proof uses `SubgroupFunctor.mem_baseChange` and the identification of
  test schemes `Lie.affineBaseTestIso`. Subgroup functors are stable
  under composition with it and its inverse.

## Cocycles of a group with a split series

* `cover_fppf`: for a finite extension $E/F$, the map
  $\operatorname{Spec}E\to\operatorname{Spec}F$ is flat, surjective and
  locally of finite presentation.
* `exists_coboundary_of_hasSplitSeries`: let $H/F$ be affine with a split
  series (`RelativeRoot.HasSplitSeries`). Let
  $c:\Gamma\to H(K)$ satisfy $c_{\sigma\tau}=c_\sigma\,\sigma(c_\tau)$ and
  be trivial on the fixing subgroup of a finite intermediate field. Then
  `GaloisCocycleFiniteRecovery.exists_finite_galois_trivial` gives a
  finite Galois $E/F$ such that $c$ is trivial on
  $\operatorname{Gal}(K/E)$. The values of $c$ then define a cocycle of
  the cover $\operatorname{Spec}E\to\operatorname{Spec}F$
  (`GaloisCocycleFiniteRecovery.value`, `GaloisCocycle.ofValues`). This
  cocycle is trivial by `Cocycle.isTrivial_fppf_of_hasSplitSeries`, and
  `GaloisCocycle.isTrivial_iff` turns triviality into a point
  $f_0\in H(E)$. Extending $f_0$ to $K$ (`GaloisPoint.relativeExtend`,
  `GaloisPoint.relativeExtend_conjugate`,
  `GaloisCocycleFiniteRecovery.extend_value`) gives $f\in H(K)$ with
  $c_\sigma=f\,\sigma(f)^{-1}$ for all $\sigma$.

## The cocycle assertion

`exists_coboundary` proves the second assertion. Take
$H=$ `Dynamic.Affine.unipotentScheme` $\lambda$. It represents
$U(\lambda)$ (`Dynamic.Affine.isRepresentedBy_unipotentHom`) by a closed
subgroup (`Dynamic.Affine.isClosedSubgroup_unipotentHom`). So $H$ is
affine, and since $M$ is smooth, $H$ has a split series
(`Dynamic.isSplitUnipotent_of_isRepresentedBy_unipotent`). The
inclusion $\iota:H(K)\to M(K)$ is an injective homomorphism. By
`mem_kostantUPlus_iff` its image is the subgroup $U$ of the statement.
Composing with the inclusion commutes with Galois conjugation.

Let $m$ be a locally constant cocycle with values in $U$. Choose
$c_\sigma\in H(K)$ with $\iota(c_\sigma)=m_\sigma$. Injectivity of
$\iota$ makes $c$ a cocycle. The cocycle identity at $(1,1)$ gives
$m_1=1$. By local constancy, $\{\sigma : m_\sigma=m_1\}$ is a
neighbourhood of $1$, so it contains the fixing subgroup of a finite
intermediate field (`krullTopology_mem_nhds_one_iff`). The previous
section gives $f\in H(K)$ with $c_\sigma=f\,\sigma(f)^{-1}$. Then
$g=\iota(f)^{-1}$ lies in $U$, and
$g^{-1}\,\sigma(g)=\iota(f)\,\sigma(\iota(f))^{-1}=\iota(c_\sigma)=m_\sigma$.

`pinnedRadicalStatement` combines `lie_isLocallyConstant` and
`exists_coboundary`.
