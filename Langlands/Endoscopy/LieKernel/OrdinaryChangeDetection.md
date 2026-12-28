# Detecting the endoscopic roots on a diagram torus

The coroot test for changing the splitting term requires an identification of the roots coming from the endoscopic group. `OrdinaryContext.FactorChoice.detect` derives this test from the dual splittings and the admissibility of the torus map. Assume connected reductivity of $S,H$ and `C.CarriesRoots`. For any root datum of the geometric target torus in $S$, with finite index type, the character $s_T$ of a factor choice satisfies

\[
 s_T(\alpha^\vee)=1 \quad\Longleftrightarrow\quad
 \alpha\in R_S\text{ and }a^*\alpha\in R_H,
\]

where $a$ maps the chart torus of $H$ to the target torus. The right hand side uses `rootFinsetFrom`.

## The test at the pinned tori

`pinned_detect` uses the common dual torus identified via the cocharacter isomorphism $\ell$. Each coroot of $S$ is a dual root. If it takes the value one on the endoscopic element, its dual root homomorphism $u$ commutes with that element. To see why its image lies in the endoscopic dual group, take the torus point $t$ obtained by evaluating the corresponding root of $S$, viewed as a dual cocharacter, at $2$. The root–coroot pairing is two, so $t$ acts on $u$ by multiplication of the parameter by $4$. Thus

\[
 u(c)= t u(c/3)t^{-1}u(c/3)^{-1}.
\]

The torus point belongs to the endoscopic dual group, and conjugation by $u(c/3)$ preserves that group by `conj_mem_dual_of_commute`. The same nontrivial root homomorphism therefore witnesses a dual root of $H$ after transport by $\ell^{-1}$. Conversely a dual root homomorphism for $H$ gives trivial evaluation by `apply_eq_one_of_isDualRootHom`.

## From pinnings to chart tori

`FactorChoice.at_conjugatingIso` allows the conjugation on the $H$ side to be the one supplied by admissibility. Changing conjugation alters each cocharacter by an element of the coroot span, on which the transported dual point is trivial. `ImageAt.root_pullback` tests equality of characters on all cocharacters by perfectness. Admissibility and the root pairing identity give the required equality on each one. `ImageAt.pullback_mem_iff` then uses `C.CarriesRoots` and injectivity of the root and coroot maps to equate membership of the pullback with membership of the pinned coroot in the image of the $H$ coroots. Transporting both roots and coroots by `conjugatingIsoRoots` now gives the claimed test.

Two auxiliary facts apply to maximal tori over a separable closure. `mem_roots_iff_transported` uses root datum existence and the surjective index correspondence of `conjugatingIsoRoots` to describe the finite root set. `galois_pairing_of_maximal` combines invariance of the lattice pairing with `IsRootDatumOf.galoisRootIndexEquiv`, which permutes roots and their corresponding coroots together.
