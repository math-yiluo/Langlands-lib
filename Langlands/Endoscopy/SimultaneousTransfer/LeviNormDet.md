# Invariance of the moving torus determinant in Levi norm charts

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.2.4 p. 35 uses the absolute value of the determinant of $1-da$ on the Lie algebra of the pinned source torus modulo the fixed subspace. For the Levi comparison of I.3.3 p. 60 and I.4.11 pp. 95–96, `LeviMatching.det_of_aligned` proves equality of the two field elements **before** taking absolute values. This is a consequence of the aligned torus diagrams of `MW.LeviNorm`, with the norm coordinates of I.1.8 pp. 11–12 and I.1.10 pp. 13–14. The embeddings and translations of the twisted origins are fixed throughout.

## Lifting the source isomorphism

Write $i$ for the linear inclusion on the source side after base change to the algebraic closure, and $j_m,j_g$ for the two pinned torus inclusions. Suppose the linear inclusion before base change is a closed immersion. The alignment supplies a group isomorphism $s$ of geometric points and an element $x$ such that

$$i(j_m(t))=x^{-1}j_g(s(t))x.$$

`LeviMatching.sourceIso` realizes this particular $s$ by an algebraic isomorphism $E$ of tori. Indeed, $\operatorname{Int}(x)\circ i\circ j_m$ lands in the closed subgroup $j_g$ on geometric points. The source torus is smooth and hence reduced over the algebraically closed field. The closed subgroup factorization criterion therefore gives an algebraic map. Cancelling $j_g$ shows that it agrees with $s$ on points, so it is surjective there. The composite with $j_g$ is a monomorphism, hence so is the map. A monomorphism of split tori surjective on the points of this infinite field is an isomorphism. The lemmas `sourceIso_comp` and `sourceIso_apply` give the triangle of morphisms and the formula on points.

## Comparison of the actions

`geometric_adjoint` base changes the twist square and uses functoriality of inner automorphisms to account for the translated Levi origin. The image of this origin is the twisted conjugate by $x$ of $j_g(u)e_g$, where $e_g$ is the ambient origin. By `adjointAt_conj` conjugation by $x$ intertwines the two ambient adjoints. The factor $j_g(u)$ acts trivially by conjugation on its own torus, as expressed by `NormChart.torus_square`. Cancelling $j_g$ proves `sourceIso_intertwines`, namely $E a_m=a_g E$ for the pinned torus actions.

Taking differentials gives an intertwining linear equivalence. `movingDet_equiv` writes the displacement maps as conjugates and applies `Weighted.LeviDiscriminant.detModuloKernel_conj` to pass to the quotients by the fixed subspaces. This gives `twistDet_of_aligned` over the algebraic closure. In `LeviCoordinates` the linear inclusion is closed by composition of the Levi and parabolic inclusions. Now the two `NormData.descends` identities and injectivity of the field embedding give `det_of_aligned`.

## Application to common strongly regular pairs

Over a nonarchimedean local field of characteristic zero, `compatible_of_aligned` combines this equality with `forward_of_aligned` applied to `MW.leviNorm`. Descent of the lower diagram gives Galois stability. `Forward.compatible` then yields `LeviMatching.Compatible` under `Bifactor.LeviBifactorStatement`, the root and pairing restrictions on common strongly regular pairs, and agreement of the factors at one such pair if any exist. The result presupposes alignment and those factor inputs. It makes no claim of relevance or existence of a common pair.
