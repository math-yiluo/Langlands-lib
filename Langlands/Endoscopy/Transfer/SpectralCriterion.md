# Spectral criterion for spherical matching

`Langlands.Endoscopy.Transfer.Spherical.SpectralCriterionStatement` is a reformulation of the comparison in Lemaire–Mœglin–Waldspurger, [*Le lemme fondamental pour l'endoscopie tordue*, §§2.8 and 3.3](https://arxiv.org/abs/1506.03383). It uses [matching on pairs with equal Satake image](Unramified.md), so it also allows the auxiliary algebra of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.6.4, p. 165.

## Quotients and hypotheses

Use compatible measures and convergent integrals over a nonarchimedean local field of characteristic zero. Let $P,Q$ be the normalized source and stable target tests and write $[\;]$ for their respective maps to the [orbital-integral quotients](../SimultaneousTransfer.md). Fix a family of rational transversals for the source. Assume that the associated matching rows determine the stable quotient, meaning that a test with zero orbital integral on all ambient-regular rows has zero stable class. Assume also a linear map $T:P.\mathrm{Q}\to Q.\mathrm{Q}$ satisfying `Matching.IsTransfer` on these rows. Finally let $(d_z)$ be any family of linear functionals separating points of the stable quotient.

Then $f$ and $g$ match precisely when $T[f]=[g]$, or equivalently when every $d_z$ takes equal values on these two classes. This uses the [raw and normalized matching comparison](Matching.md). Applied to the unit, the criterion says that the restriction of $d_z\circ T$ to the source spherical tests at $1$ equals the restriction of $d_z$ to the left auxiliary tests at $1$, for every $z$.

## Spherical restrictions

In §3.3, formula (2) describes ordinary spectral transfer by pullback along geometric transfer, and formula (1) describes spherical transfer on tests. Here `restrict` precomposes a functional with the class map and a linear family of tests. Thus the effect of spherical projection is recorded just by its values on those tests. Use the [left and right actions](Spherical.md) and suppose the auxiliary map $j$ onto the common algebra $C$ is surjective. The predicate `Commutes` for $d$ asks for a single linear functional $e$ on $C$ with

$$
 d([L_J k])=e(j(k)),\qquad
 d(T[L_G h])=d(T[R_G h])=e(i(h)).
$$

The statement identifies `Compatible` with `Commutes` for every $d_z$ together with $L_J k=R_J k$ for every eligible pair. The latter is an equality of tests and must be kept separately from the spectral comparison of classes. For any linear lift $b$ with $jb=i$, `Commutes` is equivalent to annihilation of $\ker j$ by $k\mapsto d([L_J k])$ and equality of the two source restrictions with $h\mapsto d([L_J(bh)])$. In the isomorphism case of §2.8 the kernel condition is automatic.

The statement supplies the comparison for any separating family. The existence of geometric transfer, separation by stable tempered characters, and commutation for those characters are separate mathematical inputs.
