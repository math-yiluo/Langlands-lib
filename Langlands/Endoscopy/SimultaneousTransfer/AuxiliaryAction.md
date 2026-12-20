# Descent of twisted conjugation along an induced central extension

This module proves `AuxiliaryActionStatement` ([Auxiliary](Auxiliary.md)):

```
theorem Langlands.Endoscopy.SimultaneousTransfer.auxiliaryAction :
    AuxiliaryActionStatement.{u}
```

The statement belongs to the group part of Mœglin–Waldspurger, *Stabilisation
de la formule des traces tordue*, vol. 1, I.2.1, pp. 27–28, in the notation
$H=G'$, $J=G'_1$, $C=C_1$ of [Auxiliary](Auxiliary.md). Let $F$ be a
nonarchimedean local field of characteristic zero. An `Auxiliary θ φ` datum
$E$ consists of a closed central induced torus $i:C\to J$, an fppf quotient
$\pi:J\to H$ by it, quasi-split connected reductive $J$ and $H$, and
geometrically inner automorphisms $\varphi$ of $J$ and $\theta$ of $H$ with
$\pi\circ\varphi=\theta\circ\pi$. Write $\pi$ also for the map
`E.project` $:J(F)\to H(F)$ on rational points, and $p^y=y^{-1}p\,\varphi(y)$
for the twisted conjugation of `rationalTwist φ`. The theorem gives the
structure `E.Action`:

1. $\pi:J(F)\to H(F)$ is surjective;
2. its kernel is $i(C(F))$;
3. it is an open map;
4. there is a map `act` $:H(F)\times J(F)\to J(F)$ with
   `act` $(\pi(y),p)=p^y$ for all $y\in J(F)$;
5. `act` is continuous in the acting point for fixed $p$;
6. $\pi($`act` $(x,p))=\pi(p)^x$, the $\theta$-twisted conjugation in $H(F)$;
7. `act` $(xy,p)=$ `act` $(y,$ `act` $(x,p))$.

The proof does not use the characteristic-zero hypothesis.

## Fixed points of a geometrically inner automorphism

`GeometricallyInner.map_eq_of_mem_center` says that a geometrically inner
automorphism $\varphi$ of a group scheme $J$ over a field $F$ fixes every
rational point $z$ of the scheme-theoretic centre `center J`. Let
$b:\operatorname{Spec}\bar F\to\operatorname{Spec}F$ be the base change to the
algebraic closure (`toAlgebraicClosure F`) and choose $t$ with
$b^*\varphi=\operatorname{inn}(t)$.

- The morphism $b$ is flat and surjective (`fieldExtension_fpqc`), hence an
  epimorphism of schemes. So pulling sections back along $b$,
  `basePointExtension b J`, is injective (`basePointExtension_injective`). It
  suffices to show that the pullback $w$ of $z$ is fixed by $b^*\varphi$.
- `basePointExtension_comp` says that pulling back commutes with applying a
  homomorphism: the pullback of $\varphi(z)$ is $b^*\varphi(w)$. Its proof
  transports the identity through the pullback adjunction on points
  `baseChangePointsEquiv`. The auxiliary lemma
  `baseChangePointsEquiv_basePointExtension` says that this adjunction sends
  $w$ to $z$ restricted along $b$.
- By `comp_innerIso_hom`, $b^*\varphi(w)=t\,w\,t^{-1}$. The adjunction is a
  group isomorphism and sends $w$ to the restriction of $z$, which is central
  by the restriction property of `center J`. Hence $w$ commutes with every
  point of $b^*J$ over $\bar F$, and $t\,w\,t^{-1}=w$.

## Algebraic part

- `rationalPoints_map_surjective_of_affinePoints` turns surjectivity on
  points with coefficients in $F$ (`affinePointsTarget`) into surjectivity of
  `rationalPoints.map`. It uses the comparison
  `GaloisPointComparison.rationalCoeffEquiv` and its naturality
  `rationalCoeffEquiv_map`.
- `Auxiliary.project_surjective` (item 1) applies this to the Library theorem
  `inducedTorusQuotientPointSurjectivity`
  ([InducedQuotientPointSurjectivityProof](../../GroupScheme/Torus/InducedQuotientPointSurjectivityProof.md))
  with $k=K=F$. Its hypotheses are the fields `induced`, `closed`, `central`
  and `quotient` of $E$, together with the connected reductivity contained in
  `upstairs` and `downstairs`.
- `Auxiliary.project_ker` (item 2) is the Library lemma
  `rationalPoints_ker_eq_range_of_fppfQuotient` applied to `E.quotient`.
- `Auxiliary.map_includeCenter`: $\varphi$ fixes $i(c)$ for every
  $c\in C(F)$. This is the previous section, with centrality of $i(c)$ from the
  field `central`.
- `Auxiliary.conj_includeCenter`: $p^{i(c)}=i(c)^{-1}p\,i(c)=p$, since $i(c)$
  is fixed by $\varphi$ and lies in the centre of $J(F)$
  (`IsCentral.map_mem_center`).
- `Auxiliary.conj_eq_of_project_eq`: if $\pi(x)=\pi(y)$ then $p^x=p^y$.
  Indeed $x^{-1}y$ lies in the kernel, so $y=x\,i(c)$ for some $c$ by item 2.
  Then $p^y=(p^x)^{i(c)}=p^x$ by `TwistedSpace.conj_mul` and the previous lemma.
- `Auxiliary.project_conj`: $\pi(p^y)=\pi(p)^{\pi(y)}$. This follows because
  $\pi$ is a homomorphism on points and, by the field `intertwines`,
  $\pi(\varphi(y))=\theta(\pi(y))$.

## The action

`Auxiliary.lift` chooses a preimage of each point of $H(F)$, by
`Function.surjInv` and item 1. `Auxiliary.act x p` is $p^{\,\mathrm{lift}(x)}$.
`Auxiliary.act_project` (item 4) follows from `conj_eq_of_project_eq`, since
$\mathrm{lift}(\pi(y))$ and $y$ have the same projection. Item 6 follows by
writing $x=\pi(y)$ and applying `project_conj`. Item 7 follows by writing
$x=\pi(a)$ and $y=\pi(b)$, using $\pi(a)\pi(b)=\pi(ab)$, item 4 three times
and `TwistedSpace.conj_mul`.

## Topological part

The topologies are those of `PointInstances`. Under the hypotheses of the
statement, $J(F)$ and $H(F)$ are Hausdorff, locally compact, second countable
topological groups.

- `Auxiliary.continuous_project`: $\pi$ is continuous on rational points
  (`continuous_rationalPointMap`).
- `Auxiliary.isOpenMap_project` (item 3) is the open mapping theorem
  `MonoidHom.isOpenMap_of_sigmaCompact`. The source $J(F)$ is σ-compact,
  being locally compact and second countable. The target $H(F)$ is a Baire
  space, being locally compact and Hausdorff. The map is a continuous
  surjective homomorphism.
- `Auxiliary.continuous_conj`: $y\mapsto p^y=y^{-1}p\,\varphi(y)$ is
  continuous on $J(F)$, since $\varphi$ is continuous on rational points.
- `Auxiliary.continuous_act` (item 5): a continuous open surjection is a
  quotient map (`IsOpenMap.isQuotientMap`). The composite of
  $x\mapsto$ `act x p` with $\pi$ is $y\mapsto p^y$, by item 4, and this
  map is continuous.

`Auxiliary.action` assembles these facts into `E.Action`, and
`auxiliaryAction` gives it for every datum of the statement.
