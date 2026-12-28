# Comparison of Weil indices for a common torus

`Langlands.Endoscopy.Tempered.CommonTorusWeilTransferStatement` is the coefficient calculation of AGIKMS, Appendix D, proof of Lemma D.3.1 and its use in D.4 (arXiv:2410.13504v3, pp. 185–189), with explicit inputs for the first-factor comparison and the identities of Kottwitz.

Let $F$ be a nonarchimedean local field of characteristic zero, $K$ an algebraic closure and $\psi$ a unitary additive character. The two groups $G,H$ and a commutative group $T$ are affine and locally of finite type over $F$. Use two morphisms from $T$ that are monic on underlying schemes. After base change the two targets are connected reductive and the two morphisms are split maximal tori. This presents the transferred tori using a single source. The root data on its geometric lattice have matching coroots at common roots. Their full root sets $R_H\subseteq R$ are Galois root sets, and a choice of $a$-data for $R$ is given.

Use the module topologies on the two rational Lie kernels. Assume rational bilinear forms $\beta,\beta'$ with geometric extensions $B,B'$ that are invariant, symmetric and left separating. Synchronization means equality of the two rational forms pulled back by the differentials from $T$.

There are rational complements of the two differential images with `RationalRootSpace` presentations, geometric linear isometries identifying the embeddings with scalar extension on the complements, and canonical bracket forms $Q,Q'$ in those presentations. One unit-valued function $l$ on the character lattice gives the lengths for both presentations. For each root it equals half the self-pairing of the actual coroot vector in the corresponding geometric Lie algebra.

Write $e$ for the product over symmetric Galois orbits in $R\setminus R_H$, with sign $+1$ when $l$ at the representative is a root norm and $-1$ otherwise. Let $I,I_0,w$ be complex units and $\epsilon_S,\epsilon_T,\epsilon_{T'}$ unit-valued functions of additive characters, all evaluated below at $\psi$. Assume $I_0=I e$. Set

$$
\Delta_w=\frac{\epsilon_T}{\epsilon_{T'}}(Iw)^{-1},\qquad
\Delta_{\rm opp}=(I_0w)^{-1}.
$$

Then `fourierTransferFactor` for $\psi,\beta,\beta'$ times `normalizedNilpotentFactor` for $\Delta_w,\Delta_{\rm opp},1$ equals

$$
\frac{\gamma(Q,\psi)}{\gamma(Q',\psi)}\frac{\epsilon_T}{\epsilon_{T'}}.
$$

This is one if the two Weil indices are $\epsilon_S/\epsilon_T$ and $\epsilon_S/\epsilon_{T'}$, respectively. The statement assumes the indicated change of first factor and leaves these last two identities conditional. It does not construct the transfer of tori or identify the functions with local epsilon factors.
