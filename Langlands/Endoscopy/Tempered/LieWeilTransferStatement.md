# The transfer coefficient for synchronized Lie pairings

`LieWeilTransferStatement` gives a conditional calculation in the proof of Lemmas D.3.1–2 of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin (arXiv:2410.13504v3, Appendix D.3, pp. 185–188). It derives the two orthogonal decompositions and the comparison of root forms from geometric Lie data. The change of first factor and the two Kottwitz identities enter as separate hypotheses.

Let $F$ be a nonarchimedean local field of characteristic zero, $K$ an algebraic closure, and $\psi$ a unitary additive character of $F$. Fix nested Galois root sets $R_H\subseteq R$ on a common character lattice, with $a$-data on $R$. All rational vector spaces below are finite dimensional with their module topology. Take linear splittings $V\simeq S\times U$ and $V'\simeq S\times U'$ with `RationalRootSpace` data on $U,U'$ for $R,R_H$ respectively. Suppose the following hold.

* The left-separating rational bilinear forms $\beta,\beta'$ agree on $S$. Each agrees after scalar extension of its values with the corresponding geometric pairing on the sum of the root embedding and a zero-weight map $t$ or $t'$ on $S$.
* For each common root, the pair of actual coroot vectors belongs to the $K$-span of the pairs $(t(s),t'(s))$ for $s\in S$. This records the match of the coroots even when they are not individually rational.

There are canonical bracket forms $Q,Q'$ on the rational root spaces and a common family of units realizing the half squared coroot lengths. For **any** family $B$ realizing these lengths on $R$, write $d$ for the product over the symmetric Galois orbits in $R\setminus R_H$ of the signs $+1$ for a root norm and $-1$ otherwise, evaluated at $B_\alpha$ on the chosen representative.

Let $\epsilon_S,\epsilon_T,\epsilon_{T'}$ be functions of unitary additive characters with values in the complex units, evaluated here at $\psi$. Given complex units $I,I_0,w$ with $I_0=I d$, set
$$
 \Delta_\mathfrak w=\frac{\epsilon_T}{\epsilon_{T'}}(Iw)^{-1},\qquad
 \Delta_{\rm opp}=(I_0w)^{-1}.
$$
The product $C$ of `fourierTransferFactor` for $\psi,\beta,\beta'$ and `normalizedNilpotentFactor` for $\Delta_\mathfrak w,\Delta_{\rm opp},1$ satisfies
$$
 C=\frac{\gamma_\psi(Q)}{\gamma_\psi(Q')}\frac{\epsilon_T}{\epsilon_{T'}}.
$$
In particular, if $\gamma_\psi(Q)=\epsilon_S/\epsilon_T$ and $\gamma_\psi(Q')=\epsilon_S/\epsilon_{T'}$, then $C=1$. The statement does not construct the related tori or identify the three functions with arithmetic epsilon factors.
