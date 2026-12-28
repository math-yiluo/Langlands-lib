# Splitting the integral by compact characters

`DualCosetsStatement` isolates the measure calculation in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, III.2.6, pp. 336–337, between the full dual integral and the sum of integrals over unramified parameters.

Take a second countable totally disconnected locally compact Hausdorff abelian group $D$ with dual Haar measures $\mu,\nu$ in the sense of `IsDualHaar`. Write $C$ for a compact open subgroup and $L=C^\perp$. The measurable parametrization $w:U\to\widehat D$ with probability measure $du$ satisfies $\nu|_L=\nu(L)w_*du$. Write $r(\kappa)$ for the restriction `compactCharacter C κ` valued in $\mathbb C^\times$.

Fix a finite-index subgroup $N\subset C$. Let $F$ be measurable and integrable on the dual, vanishing unless $r(\kappa)$ is trivial on $N$. Index a family $B_\chi$ of functions on $U$ by algebraic complex characters of $C$. Require $B_\chi=0$ if $\chi$ is nontrivial on $N$. For each remaining character assume a unitary continuous lift $\kappa_\chi$ with $r(\kappa_\chi)=\chi$ and $B_\chi(u)=F(\kappa_\chi w(u))$.

Then $B$ has finite support in $\chi$ and
$$
\int_{\widehat D} F(\kappa)\,d\nu(\kappa)
=\mu(C)^{-1}\sum_\chi\int_U B_\chi(u)\,du.
$$
The finite-index condition lets the sum use the algebraic character type of `TwistAxes`. The statement assumes the parametrization of $L$ alone and derives the formula for all contributing translates, with the factor fixed by dual Haar normalization.
