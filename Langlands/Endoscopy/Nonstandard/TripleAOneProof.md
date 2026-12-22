# Doubling in split rank one: proof

The theorem `Langlands.Endoscopy.Nonstandard.tripleAOne` proves [`TripleAOneStatement`](TripleAOne.md). The statement specializes the terminal coroot rule $j_*(\check\alpha_{1,n})=2\check\alpha_{2,n}$ of Waldspurger, *L’endoscopie tordue n’est pas si tordue*, §1.7, p. 14 (`waldspurger-endoscopie-tordue-2006-manuscript`, SHA-256 `5d4b25c8b67140aad537efaba3fe509b842ea381c4c9d428f63560ac68a3daae`), to $n=1$. Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, I, III.6.1, p. 376 (`moeglin-waldspurger-2016-twisted-stabilization-1`, SHA-256 `2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`), treats the $B,C$ cases for $n\ge2$. The rank-one statement is a derived check. The proof below does not follow those sources: in rank one everything reduces to a homothety of ratio $2$ on one split group. The helper declarations are in the namespace `TripleAOneProof`.

## The pinned model

Take the group to be `SpecialLinear.groupScheme (Fin 2)` over $F$. Its diagonal torus at the pivot index `0` is maximal (`SpecialLinear.isMaximalTorus_diagonalTorus`) and split over $F$ (`SpecialLinear.isSplitTorus_diagonalTorus`). `exists_galoisPinning_of_splitMaximalTorus` gives a Galois pinning datum whose torus is isomorphic to that diagonal torus. `exists_pin` uses this isomorphism to transfer the split property, so the torus of the chosen pinning is split over $F$. `model` is this group with the pinning chosen by `Classical.choose`.

Since the pinned torus is split, every $\sigma\in\mathrm{Gal}(K/F)$ fixes every character (`TrivialStarInnerTwist.galoisRepresentation_of_isSplitTorus`). `StarActionIndependence.galoisAction_weightMap_apply` and `StarActionIndependence.equiv_ext_of_weightMap` turn this into `galoisAction_eq_one`: the Galois action on the based root datum is trivial. It lies in the based-root-datum automorphisms, so `GaloisPinningData.starAction_eq_galoisAction` identifies it with the star action. This gives the rational-chamber condition `chamber`. `quasiSplit` then follows from `quasiSplit_of_rationalChamber`, applied to `diagramStandardLevi`.

The binary symplectic group is identified with this model by `SpecialLinear.BinarySymplectic.symplecticIso`. Both sides of the triple are simply connected by `SpecialLinear.isSimplyConnected (Fin 2)`.

## The triple

`triple` is a triple from `model` to itself. Its isogeny is `Isogeny.homothety` with the unit $2$, so both rational maps are multiplication by $2$. The identification of roots is `Equiv.refl` and the scale is constantly $2$. The trivial Galois actions make compatibility with the isogeny the $\mathbb Q$-linearity of the identity base changes. The conditions on positive roots, simple roots and coroots then hold by definition. The root condition asks that $2$ is positive and that $2\cdot\alpha=2\cdot\alpha$.

## The map on the torus Lie algebra

`lieMap_eq` shows that the induced map on geometric torus Lie algebras is $X\mapsto 2X$. The map is `toralTransport`, and `toralTransport_eval` evaluates it at a character $\chi$. The rational pull-back of $\chi$ is $2\chi=\chi+\chi$, so the image of $X$ takes the value $X(\chi+\chi)=2X(\chi)$ at $\chi$.

## Scaling stable classes

For a Galois pinning datum $d$ over any field extension $K/F$, a torus vector $X$ and $c\in F$, `smul_mem` shows that $cY$ lies in the stable class of $cX$ whenever $Y$ lies in the stable class of $X$. Here $cX$ means $\iota(c)X$ for the structure map $\iota:F\to K$. By `DiagramLieCoverTorus.mem_iff_vec`, $Y$ belongs to the class of $X$ if and only if some geometric point $g$ moves the base change of $Y$ to the vector of $X$. The base change is semilinear along $F\to K$, and the adjoint action and the vector are $K$-linear. So the same $g$ moves the base change of $cY$ to $\iota(c)$ times the vector of $X$, and that is the vector of $\iota(c)X$. For $c\neq0$, `image_smul` applies this to $c$ and to $c^{-1}$ and gets
$$
c\cdot\mathcal C(X)=\mathcal C(\iota(c)X).
$$
`regular_smul` shows that a nonzero multiple of a regular torus vector is regular, because each root value is multiplied by $c$.

`scaleClass` therefore sends a regular stable class $C=\mathcal C(X)$ to the regular stable class $cC=\mathcal C(\iota(c)X)$. `scaleClass_inv` and `scaleClass_inv'` show that scaling by $c^{-1}$ inverts it. `doubling` is the bijection $C\mapsto 2C$ with inverse $C\mapsto\tfrac12C$. It is valid since $2\neq0$ in characteristic zero, and its underlying set is $2C$ by definition.

## Correspondence

`corresponds_iff` characterizes `Corresponds`. By definition, $Y$ and $Z$ correspond if and only if some regular torus vector $X$ has $Y\in\mathcal C(X)$ and $Z\in\mathcal C(\mathrm{lieMap}\,X)$. By `lieMap_eq` and `image_smul` with $c=2$, the second class is $\mathcal C(2X)=2\,\mathcal C(X)$. So the pair corresponds if and only if the regular stable class $C=\mathcal C(X)$ contains $Y$ and $2C$ contains $Z$. Conversely, a regular stable class $C$ has the form $\mathcal C(X)$ for some regular $X$ by definition, which gives the other direction.

`tripleAOne` assembles these parts for every characteristic-zero field $F$ with algebraic closure $K$. The data equalities hold by `rfl`.
