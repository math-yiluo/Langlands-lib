# Spectral parameters of omega-representations

In *Stabilisation de la formule des traces tordue*, vol. 1, IV.1.2, p. 428, Mœglin and Waldspurger give the equation
$$
 \mu(\pi)+\mu(\omega)=\theta^{-1}(\mu(\pi))
$$
when the ordinary representation $\pi$ in an $\omega$-representation is irreducible. `OmegaSpectralParametersStatement` expresses this equality of Weyl orbits on any split Cartan. It also treats nonzero admissible ordinary representations with scalar infinitesimal character. This latter hypothesis refers to the actual action on the Harish-Chandra module, so a common generalized eigencharacter alone does not suffice.

Let $R$ be a real reductive model of inner type and let $\omega$ be a continuous complex character of its group. There is a complex linear form $\eta$ on the complexified Lie algebra that kills brackets and whose value at $1\otimes X$ is the derivative of $t\mapsto\omega(\exp(tX))$ at zero. For each topological twisted space there is an automorphism $\zeta$ of the complex enveloping center induced at every twisted point by a differential satisfying `IsTwistedDifferential`. On each split Cartan $H$ this action has a representative $T$ as in `IsCartanRepresentative`.

Fix any such $T$ and a Hilbert $\omega$-representation whose ordinary action is admissible. If that action is topologically irreducible, its Harish-Chandra module has a unique infinitesimal character $\chi$. Whenever the Hilbert space is nonzero and the module has infinitesimal character $\chi$, let $P(\chi)$ denote its set of Harish-Chandra parameters on $H$. Then $P(\chi)$ is nonempty and
$$
 \{\Lambda\circ T:\Lambda\in P(\chi)\}
 =P(\chi\circ\zeta)=P(\chi)+\eta|_H.
$$
Precomposition gives the inverse dual action in the displayed equation of IV.1.2. This comparison uses neither a chosen positive system nor a finite-order hypothesis on the twist. The construction of a shifted fixed space is a separate step.

The ingredients are scalar action for irreducible admissible modules of inner type, `TwistedCenterActionStatement` for a point adapted to the maximal compact and the common center action, `TwistedInfinitesimalCharacterStatement` for the comparison on one parameter, and `CartanTwistRepresentativeStatement` for passage to whole orbits. In particular the two transformed parameters have the common character required by `InfinitesimalBlocks.twisted` whenever the specified Cartan action and shift are used for the blocks.
