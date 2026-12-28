# Spectral labels of infinitesimal character blocks

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, IV.2.2, p. 444 groups elliptic characters by infinitesimal character. IV.3.4, pp. 461 and 463 uses the ambient spectral types of these blocks to control support under transfer. `SpectralCharacterLabelsStatement` derives the ambient labels and their finite fibres from the ordinary character equations of IV.1.2, p. 428, in cocharacter coordinates.

Fix a finite real crystallographic pairing, a regular form defining positive roots and an automorphism $\theta$ preserving this system. As in `TwistedSpectralOrbit`, let $\omega$ be the parameter of the twisting character and $\delta$ a Weyl-invariant shift with $\delta\circ\theta=\delta+\omega$.

`InfinitesimalBlocks` uses the following inputs at one Levi.

* A `SpectralCartan` with real cocharacter map $c$ in a finite dimensional complex Lie algebra. An automorphism of the Cartan as a complex vector space agrees with $\theta$ on $c(M)$, and a Cartan form restricts there to $\omega$.
* An inner product space of distributions with `PW.Blocks`, basis and an action diagonal on these blocks. The local labels index distinct characters $\chi_\xi$ of the enveloping center.
* For each $\xi$ there is a Harish-Chandra parameter $\Lambda$ of $\chi_\xi$ such that pullback by the Cartan automorphism and addition of the Cartan form give parameters for a common character. This compatibility is a hypothesis on the infinitesimal characters. Its derivation from a twisted representation requires representation theory.

`Labels` characterizes a map $j$ to the fixed Weyl quotient. For **every** parameter $\Lambda$ of $\chi_\xi$, the shifted points $\delta+y$ in the ordinary ambient orbit of $\Lambda\circ c$ are exactly those with $[y]=j(\xi)$. The statement asserts that there is a unique such map. `characters` uses it in `PW.Levi.Characters`, retaining the basis and the center action.

For this map each ambient type has only finitely many local labels above it. This is the fibre condition used in `ImaginarySupport`. Moreover, suppose a nonzero simultaneous eigenvector has character $\psi$ with parameter $\Lambda$, and $\delta+y$ lies in the ordinary ambient orbit of $\Lambda\circ c$. Then $\psi$ occurs as some $\chi_\xi$ with $j(\xi)=[y]$. This gives the local label needed to place trace evaluations in `PW.Levi.Characters.eigenSpan`.
