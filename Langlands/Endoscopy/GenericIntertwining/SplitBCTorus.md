# Torus coordinates from the standard split Levi parameter

`SplitBCTorusStatement` constructs compatible general linear coordinates in the p-adic central character calculation for AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, v3, §1.7 and Appendix A.6, Lemma A.6.1. The archimedean application is separate.

Let $F$ be p-adic and let $c$ be the cuts of the standard Levi of $\mathrm{Sp}_{2n}$ or split $\mathrm{SO}_{2n+1}$. Assume a nonzero representation of this Levi has the tempered Levi parameter data for the Artin normalization of a full correspondence. Fix a reciprocity candidate and a Weil element $w$ above $-1$. Let $t_0$ be any evaluation of the absolute cocharacter lattice in $\mathbb C^\times$.

There is a torus evaluation $t$ agreeing with $t_0$ on every residual axis, with the following properties.

* For each cut $k$, all positive coordinate axes in the block give the same standard weight parameter $\varphi_k$ of dimension the width of the block. In the base Weil model one can write $\varphi_k(w,1)=C_k U_k C_k^{-1}$, where $U_k$ is upper triangular and its $j$-th diagonal entry is $t(e_{\operatorname{slot}(c,k,j)})$.
* `GLBlocks.Occurs` holds for $t$ and the original representation in the standard matrix frame. Thus every nonzero signed block has an actual nonzero general linear generator for the central character calculation.

This derived assertion provides the general linear part of the torus evaluation. It leaves the residual values available for a compatible choice from the residual parameter and makes no claim about conjugation on the whole dual Lie algebra.
