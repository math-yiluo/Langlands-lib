# Local vanishing at the finite levels by duality

This module proves the finite-level case of Proposition 3.4.5 of T. Kaletha,
*Global rigid inner forms and multiplicities of discrete automorphic
representations*, `kaletha-global-rigid-inner-forms-2018`, PDF SHA-256
`01d4056abd3b3319414a2125bf8b648b8236896048c83cd865e39eecd0ca1725`, p. 35:
the image of a continuous crossed homomorphism into the band $P_{\dot V}$ at
each finite level is a coboundary. Kaletha identifies
$H^1(\Gamma_v,P_{E,\dot S_E,N})$ with the dual of $H^1(\Gamma_v,M_{E,\dot S_E,N})$
by local duality ([NSW08, Theorems 7.2.6, 7.2.17]) and uses the vanishing of the
colimit of the latter. This module uses the same two ingredients at a single
level. The namespace is `Langlands.Endoscopy.Rigid.Global`.

## Main result

`exists_proj_eq_inv_mul_smul`: let $v$ be a place and
$c:\Gamma_v\to P_{\dot V}(\bar F)$ continuous with
$c(\sigma\tau)=c(\sigma)\cdot\operatorname{decomp}_v(\sigma)\,c(\tau)$. For every
index $i$ there is $p\in P_i(\bar F)$ (`LevelPoints ι i (AlgebraicClosure F)`)
with
$$\operatorname{proj}_i(c(\sigma))=p^{-1}\cdot\operatorname{decomp}_v(\sigma)\,p
\quad\text{for all }\sigma\in\Gamma_v.$$

## The local character module and its Cartier dual

- `LocalCharacters ι i v` is the multiplicative group of `M ι i` with
  $\Gamma_v$ acting through $\operatorname{decomp}_v$. As a representation over
  $\mathbb Z$ (`mulRep` of [LevelCocycles](../LevelCocycles.md)) it is
  `LocalCharacters.rep ι i v`. It is finite (`finite_rep`) and smooth
  (`isSmoothRep`): the local subgroup of the index, which is open, acts
  trivially, because its image under $\operatorname{decomp}_v$ lies in the level
  subgroup of $i$ (`smul_eq_self_of_mem`). The element of `rep` given by a
  character $\varphi$ is `ofChar ι i v φ`.
- `inflHom h` is inflation $M_i\to M_j$ for $i\le j$, as a morphism of
  representations (`inflate_smul`).
- `LocalCharacters.dual ι i v` is the Cartier dual
  $\operatorname{Hom}(M_i,\overline{F_v}^{\times})$ (`cartierDual`).
- `toDual ι i v` sends a global point $x\in P_i(\bar F)$ to the character
  $\varphi\mapsto x(\varphi)$ of $M_i$ with values in $\overline{F_v}^{\times}$,
  through the chosen embedding $\bar F\to\overline{F_v}$
  (`LevelPoints.extendEquiv` in [GeometricLocalization](GeometricLocalization.md),
  `characterDual` in [LevelCartierDual](../LevelCartierDual.md)). It is
  injective (`toDual_injective`) and turns products into sums (`toDual_mul`,
  `toDual_one`, `toDual_inv`). It is equivariant: `toDual_smul` follows from the
  defining equation of the decomposition map (`extendEquiv_smul_eval`, as in
  `extendBand_smul_eval` of [LocalVanishingStatement](LocalVanishingStatement.md)).
  It intertwines the transition maps of the band with the dual of inflation
  (`dualMap_inflHom_toDual`).

## Classes

`levelCocycle c i` is $\sigma\mapsto\texttt{toDual}(\operatorname{proj}_i(c(\sigma)))$,
a locally constant crossed homomorphism into the Cartier dual
(`isLocallyConstant_levelCocycle`, `levelCocycle_mul`). By
`ProfiniteCohomology.exists_cocycles_one_of_crossedHom` it is a $1$-cocycle $z_i$
of continuous cochains (`exists_levelCocycle`).

## Vanishing of the classes

- `eq_zero_of_forall_coeffMap_eq_zero` is an abstract criterion. Let $D$ and $A$
  be smooth representations and $\gamma\in H^1(\operatorname{Hom}(A,D))$.
  Suppose $\gamma=0$ as soon as its cup product with all of $H^1(A)$ vanishes.
  Suppose further that for each $x\in H^1(A)$ there is a morphism $f:A\to B$
  killing $x$ such that $\gamma$ is the image of a class $\gamma'$ under the dual
  of $f$. Then $\gamma=0$. The proof uses naturality of the cup product with the
  evaluation pairing (`cupPairing_evalPairing_cohomologyMap`).
- `levelClass_eq_zero` applies the criterion with $A=M_i$. For $x\in H^1(\Gamma_v,M_i)$
  represented by a crossed homomorphism $y$, `exists_inflate_eq_smul_sub_self` of
  [LocalVanishingCharacters](LocalVanishingCharacters.md) gives $j\ge i$ with
  $\operatorname{infl}(y)$ a coboundary. The dual of inflation carries the class
  of $z_j$ to the class of $z_i$ by `dualMap_inflHom_toDual` and
  `proj_transition`.
- The hypothesis of the criterion is the injectivity of
  $H^1(\operatorname{Hom}(M_i,\overline{F_v}^{\times}))\to
  \operatorname{Hom}(H^1(M_i),\mathbb Q/\mathbb Z)$. At a finite place it is local
  Tate duality (`GaloisCohomology.PoitouTate.localTateDualityStatement`, the
  flipped `localTatePairing` is bijective). At a real place it is
  `GaloisCohomology.realLocalDuality` (the flipped `orderTwoDualityPairing` in
  degrees $(1,1)$ is bijective). Both pairings are an invariant map applied to
  the cup product with the evaluation pairing, so the vanishing of the cup
  products gives the vanishing of the pairing. At a complex place $\Gamma_v$ is
  trivial (`GaloisCohomology.eq_one_of_isComplex`), and $p=1$ works because
  $c(1)=1$.
- Finally a vanishing class gives $a$ in the Cartier dual with
  $z_i(\sigma)=\sigma a-a$ (`cohomologyπ_one_eq_zero_iff`). The point $p$ with
  $\texttt{toDual}(p)=a$ satisfies the claimed identity, which follows by
  injectivity and equivariance of `toDual`.
