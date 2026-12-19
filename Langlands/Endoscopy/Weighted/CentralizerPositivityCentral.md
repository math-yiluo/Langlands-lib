# Central components of the Iwasawa heights

The module `Langlands.Endoscopy.Weighted.CentralizerPositivityCentral` proves that the Iwasawa
heights of the points of the chamber subgroups have no central component. Let
`D : TwistedHeightData B U M R a` be height data on the subtorus space $\mathfrak a$ of a
[`LeviTorus`](CentralizerRealization.md) $A$ of a Levi subgroup $m : M\to G$. If $S$, $S'$ are
chambers (`parabolics R a`) and $n\in N(S')$, then
$$\langle z, H_S(n)\rangle = 0\quad\text{for every } z\in\mathfrak a \text{ orthogonal to all roots of } R .$$
In the proof of Arthur's positivity lemma
([`CentralizerPositivityStatement`](CentralizerPositivity.md); Arthur, Invent. Math. 32 (1976),
Lemma 3.6) this is the statement that $-H_S(n)$ has no component in
$\mathfrak a_G$, the central space `centralSpace R`. The final form for the actual heights of the
centralizer descent (Waldspurger 2009, §4.3) is
`CentralizerHeightData.IsActual.inner_height_eq_zero`.

The argument: the rational characters of $G$ restrict to $\theta$-fixed characters of $M$
(after a nonzero integral multiple), and these pair to zero with $H_S(n)$ because they are
trivial on $N(S)$, on $n$ and of absolute value one on $K$. The linear forms on $\mathfrak a$
given by the rational characters of $G$ are invariant under the reflections of the roots, so
they factor through the orthogonal projection onto the central space. Finally the rational
characters of $G$ together with the roots separate the cocharacters of the central part of $A$.

## Characters vanish on the chamber subgroups

* `rationalCharacterEval_eq_one_of_mem_unipotent`: a rational character of $G$ is $1$ on the
  rational points of a dynamic unipotent subgroup $U_G(\lambda)$, because these lie in the
  derived subgroup (`Dynamic.unipotent_le_derivedSubgroup`) and the derived subgroup lies in the
  kernel of every character (`derivedSubgroup_le_range_kernelι`).
* `TwistedHeightData.abs_rationalCharacterEval_of_mem_level`: on the integral level $K$ every
  rational character of $G$ has normalized absolute value $1$ (the compact group $K$ lies in the
  common kernel of the norm characters).
* `TwistedHeightData.pair_height_eq_zero`: let $\chi$ be a $\theta$-fixed character of $M$ with
  $\chi(x)=\psi(\mathrm{embedM}\,x)$ for a rational character $\psi$ of $G$. If $\psi$ is trivial
  on $N(S)$ and $\psi(n)=1$, then $\langle\chi, H_S(n)\rangle=0$. Write $n=u\,x\,k$ by the field
  `factor`; `height_pair` expresses $\exp\langle\chi,H_S(n)\rangle$ through the absolute value
  of $\chi(x)$, and $\chi(x)=\psi(k)^{-1}$ has absolute value $1$, so the exponential is $1$.
* `RootRealization.rationalCharacterEval_eq_one_of_realizesUnipotent`: under `RealizesUnipotent`,
  every rational character of $G$ is trivial on $N(P)$ for each chamber $P$ of the subtorus
  space. The chamber $P$ is the positive set of a regular cocharacter of $A$
  (`RootRealization.exists_regular_cocharacter`), and there $N(P)$ is the group of rational
  points of a dynamic unipotent subgroup.

## Character forms on the realized space

For a [`RootRealization`](CentralizerRealization.md) `Rr` of $i : A_0\to G$:

* `RootRealization.charFunctional ψ`: the linear form $L_\psi$ on the realized space given by
  $\psi\circ i$, with $L_\psi(\mathrm{vector}\,\nu)=\langle\psi\circ i,\nu\rangle$
  (`charFunctional_vector`).
* `RootRealization.latticePairing_torusCharacterRestrict_normalizingAut`: $\psi\circ i$ is
  invariant under the action of the normalizer of $A_0$.
* `RootRealization.charFunctional_root`: under `RealizesReflections`, $L_\psi(\alpha)=0$ for
  every root $\alpha\in R$ in the realized space. The reflection $s_\alpha$ is realized by a
  normalizer point (`RootRealization.exists_reflection`), so
  $L_\psi(\nu) = L_\psi(s_\alpha\nu) = L_\psi(\nu) - c\,L_\psi(\alpha)$ with $c\neq0$ for a
  cocharacter $\nu$ not orthogonal to $\alpha$.
* `RootRealization.exists_inner_eq`: every linear form on the realized space is the inner product
  with a vector of it (Riesz representation in finite dimension).
* `RootRealization.centralSpace_le_space`: the central space of $R$ lies in the realized space,
  since the auxiliary roots `pad` belong to $R$ and span the orthogonal complement of the
  realized space.
* `RootRealization.exists_central_charFunctional`: under `RealizesReflections`, $L_\psi$ is the
  inner product with a vector of the central space: the representing vector is orthogonal to the
  roots of `pad` (it lies in the realized space) and to the other roots by `charFunctional_root`.
* `RootRealization.exists_root_of_mem_relativeRoots`: every relative root of $i$ is realized by a
  root of $R$: its representing vector lies in $R$ by the field `roots`.
* `RootRealization.subtorusSpace_le_space`: the subtorus space lies in the realized space.

## Central separation on the Levi torus

* `LeviTorus.cocharacter_eq_zero`: for $G$ connected reductive, a cocharacter $\nu$ of $A$ at
  whose image in $A_0$ all relative roots and all restrictions of rational characters of $G$
  vanish is trivial. As the relative roots vanish, the image of $\nu$ is central
  (`rootAnnihilatorCentrality`), hence factors through the maximal split central torus $Z$ of $G$
  (`splitComponentStatement`, `IsSplitComponent.exists_factor`). The characters of $G$ restrict
  to a subgroup of finite index of $X^*(Z)$
  (`IsSplitComponent.finiteIndex_range_characterRestrict`), so the factor is $0$. Since $m$ is a
  monomorphism (the field `centralizer`), $\nu$ composed with $A\to M$ is trivial, so every
  $\theta$-fixed character of $M$ pairs to zero with $\nu$; by the field `finiteIndex` every
  character of $A$ has a nonzero multiple of this form, and $\nu=0$ by the perfect pairing on the
  split torus $A$.
* `LeviTorus.eq_zero_of_eval`: the real form. The annihilator in $\mathbb R\otimes X_*(A)$ of a
  finite generating set of the subgroup spanned by those characters is defined over the
  integers (`RealTorusSpace.rootAnnihilator_le_iff_integral`), and its integral points vanish by
  the integral form.
* `LeviTorus.restrictCharacter_characterRestrict`, `latticePairing_comp`,
  `eval_cocharacterMapReal`: compatibilities of restriction of characters with the maps
  $A\to A_0\to G$ and $A\to M\to G$ (the field `inLevi`), on integral and on real cocharacters.

## The vanishing theorem

`TwistedHeightData.inner_height_eq_zero` assumes $G$ connected reductive, `RealizesReflections`,
that $\mathfrak a$ is a Levi space (`IsLeviSpace R a`), $\mathrm{embedM}=m$, the pairing of `D`
realized by restriction to $A$ (`RealizesPairing`), every rational character of $G$ trivial on
the subgroups $N(P)$, and the following supply of $\theta$-fixed characters: for every rational
character $\psi$ of $G$ there are $\psi'$ and an integer $c\ne0$ with $\psi'\circ m$
$\theta$-fixed and $\psi'|_A = c\,\psi|_A$. Its proof:

1. For each $\psi$ take $\psi'$, $c$ as above and $\chi=\psi'\circ m$. By `pair_height_eq_zero`,
   $\langle\chi,H_S(n)\rangle=0$. On generators of $\mathfrak a$ the pairing with $\chi$ equals
   $c\,L_\psi$ (`RealizesPairing`), hence on all of $\mathfrak a$ by induction on the span, and
   $L_\psi(H_S(n))=0$.
2. Let $y$ be the orthogonal projection of $H_S(n)$ onto the central space. By
   `exists_central_charFunctional`, $L_\psi(y)=\langle z_\psi,y\rangle=\langle z_\psi,H_S(n)\rangle
   =L_\psi(H_S(n))=0$ for every $\psi$.
3. The central space lies in every flat (`centralSpace_le_leviSpaceOf`), hence in $\mathfrak a$,
   and $\mathfrak a$ is the image of $\mathbb R\otimes X_*(A)$; so $y$ is the image of a real
   cocharacter $w$ of $A$. All relative roots vanish at $w$ (they are realized by roots of $R$,
   and $y$ is central) and all rational characters of $G$ vanish at $w$ (step 2). By
   `LeviTorus.eq_zero_of_eval`, $w=0$, so $y=0$ and $H_S(n)$ is orthogonal to the central space,
   which contains every $z\in\mathfrak a$ orthogonal to all roots.

## Supplying the hypotheses

* `TwistedHeightData.isConnectedReductive`: the ambient group of height data is connected
  reductive, as the generic fibre of the reductive model (`IsReductive.isConnectedReductive_algebraMap`,
  `IsConnectedReductive.of_iso`).
* `characterTwistDifference δ`: the endomorphism $\chi\mapsto\chi\circ\delta-\chi$ of the rational
  characters, for an endomorphism $\delta$.
* `exists_pow_aeval_eq_zero`: for an endomorphism $T$ of a finitely generated free abelian group
  there are $k$ and $g\in\mathbb Z[X]$ with $g(0)\ne0$ and $T^k g(T)=0$ (write the characteristic
  polynomial as $X^k g$ with $X\nmid g$ and apply Cayley–Hamilton).
* `apply_eq_zero_of_pow_apply_eq_zero`: if $\ker T^2=\ker T$ then $\ker T^k\subseteq\ker T$.
* `LeviTorus.exists_fixed_multiple`: let $m\circ\delta_M=\delta\circ m$ and let $\theta$ be
  $\delta_M$ on rational points. Put $T=\delta^*-1$ on $X^*(G)$ (finitely generated free:
  `rationalCharacters_free_finite_of_smooth`), take $g$, $k$ as above, and
  $\psi'=g(T)\psi$, $c=g(0)$. Then $\chi=\psi'\circ m$ satisfies $T_M^k\chi=0$ for
  $T_M=\delta_M^*-1$, since $m^*$ intertwines $T$ and $T_M$. The kernel of $T_M^2$ is that of
  $T_M$: if $T_M^2\chi_0=0$, the character $T_M\chi_0$ is $\theta$-fixed and restricts trivially
  to $A$ (since $A\to M$ is $\delta_M$-fixed, by the field `fixed` and as $m$ is a
  monomorphism), so it is $0$ by the field `injective`. Hence $T_M\chi=0$: $\chi$ is
  $\theta$-fixed. As $A$ is $\delta$-fixed, $T$ restricts to zero on $A$, so
  $\psi'|_A = g(0)\,\psi|_A$, writing $g = X\cdot g' + g(0)$.
* `TwistedHeightData.inner_height_eq_zero_of_twist` (for $\mathrm D.\theta=\theta$ induced by
  $\delta_M$) and `TwistedHeightData.inner_height_eq_zero_of_refl` (for $\mathrm D.\theta$ the
  identity, with $\psi'=\psi$, $c=1$) discharge these hypotheses from `RealizesUnipotent`.
* `CentralizerHeightData.IsActual.inner_height_eq_zero`: for a
  [`CentralizerArrangement`](CentralizerArrangement.md) and actual height data, the vanishing
  holds for the twisted heights on $G$ (with $\delta_M$ from the twisted Levi model, via the
  field `preserves`) and for the heights on the centralizer $D$; the Levi spaces and the
  realized reflections are fields of the arrangement.
