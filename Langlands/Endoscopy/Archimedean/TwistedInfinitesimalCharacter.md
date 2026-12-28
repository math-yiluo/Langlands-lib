# Covariance and the twisted infinitesimal character

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, IV.1.2, p. 428 deduces $\mu(\pi)+\mu(\omega)=\theta^{-1}(\mu(\pi))$ for an irreducible representation extending to an $\omega$-representation. `TwistedInfinitesimalCharacterStatement` expresses this as a common character of the enveloping center, before taking Weyl orbits. This gives the parameter comparison used by `InfinitesimalBlocks.twisted` in `SpectralCharacterLabels` when each local character has a parameter and a realization as below.

Let $R$ be a real reductive group and $\omega$ a continuous complex multiplicative character. Its complexified differential $\eta$ vanishes on brackets and has value on $1\otimes X$ equal to the derivative of $\omega(\exp(tX))$ at zero. The same $\eta$ works for all the following data.

* Choose $\delta$ in a twisted space, with $K\delta\subseteq\delta K$ for the specified maximal compact subgroup. Let $E$ be a complex Lie algebra automorphism such that, for each real $X$, there is a real $Y$ with $E(1\otimes X)=1\otimes Y$ and $\exp(tY)\delta=\delta\exp(tX)$ for all real $t$.
* Take an `OmegaRepresentation` with nonzero ordinary Hilbert space, admissible for $K$. Assume its Harish-Chandra module has scalar infinitesimal character $\chi$. This scalar action suffices in place of irreducibility.
* Let $\Lambda$ be any Harish-Chandra parameter of $\chi$ on $H$. Suppose a complex Lie algebra automorphism $F$ acts on the enveloping center just as $E$ does and restricts on $H$ to an automorphism $T$ of its complex vector space. This allows different representatives for the operator at $\delta$ and the Cartan action.

Then both $\Lambda\circ T$ and $\Lambda+\eta|_H$ are parameters of $\chi\circ U(E)|_{Z}$, where $U(E)$ denotes the induced automorphism of the universal enveloping algebra and $Z$ its center. Pullback by $T$ is the inverse action on the dual. The plus sign comes from the factor $\omega(g)$ in $\widetilde\pi(\delta g)=\omega(g)\widetilde\pi(\delta)\pi(g)$. The compact and Lie algebra compatibilities and the availability of a Cartan representative are hypotheses here.
