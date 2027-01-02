# Restriction of continued weights across chamber systems

`BlockRestrictionStatement` is a finite-dimensional consequence of the
regular chamber formula used to implement the restriction argument in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, III.2.6, p. 337. It separates comparison of individual standard
intertwiners from comparison of their weights. The auxiliary spaces may
have different dimensions, as can occur when adjoining central variables.

Let $D,D_0$ be two weight blocks with root sets and Levi spaces
$(R,a),(R_0,a_0)$. Assume a bijection $e$ of their parabolics and a
continuous real linear map $f:a^*\to a_0^*$ such that
$\theta_T(\ell)=\theta_{eT}(f\ell)$ for every chamber and displacement.
Here $\theta$ uses the volume normalization of `GMFamily.theta`.
Let $p$ be a continuous open map between the imaginary parameter tori.
Use `WeightBlock.Regular` on a dense open set $S$ in the first torus
and a dense set $S_0$ in the second. In particular the fractions defining
the two weights have nowhere vanishing denominators on their tori.

Fix a continuous complex linear map $i$ on the input coordinates. At
$s\in S$ with $p(s)\in S_0$, for each $T$ suppose there are an output
map $j$ and nonzero complex constants $c,d$ such that near $\ell=0$

$$
jJ_T(s,\ell)=c J^0_{eT}(p(s),f\ell)i,
\qquad iJ'_T(s,\ell)=d {J^0}'_{eT}(p(s),f\ell)j.
$$

These data may depend on $s,T$. Then $iD.\mathrm{weight}(s)$ equals
$D_0.\mathrm{weight}(p(s))i$ at **every** $s$. The two independent
scalings cancel in the chamber formula, which uses the opposite product
at half the displacement. The statement assumes the comparison of
intertwining germs and compatibility of the chamber denominators.
