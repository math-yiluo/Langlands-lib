# Spectral parameters for a common infinitesimal character

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, IV.1.2, p. 428 and IV.3.4, p. 461, use the infinitesimal parameter of an ordinary representation of finite length whose irreducible constituents all have the same parameter. `PrimarySpectralCharacterStatement` extends the orbit calculation to this situation. Central operators may have a nilpotent part on the whole module.

For a real reductive model $R$ and a Hilbert representation $V$, `CommonInfinitesimalCharacter R V χ` means that $\chi$ is the infinitesimal character of every simple subquotient of the canonical Harish-Chandra module. These subquotients are $b/a$ for covers $a\lessdot b$ in the lattice of subspaces stable under both the maximal compact subgroup and the complexified Lie algebra. If the module has finite length, the assertion implies `HasGeneralizedInfinitesimalCharacter R V χ`. Indeed each central operator minus its prescribed scalar lowers a composition series.

Now suppose $R$ is of inner type and the twisted space is topological. Let $\eta$ be a bracket-annihilating linear form on the complexified Lie algebra giving the derivatives of $\omega$ along all real one-parameter subgroups at zero. Suppose the ordinary Hilbert action of an $\omega$-representation is nonzero, admissible and has generalized infinitesimal character $\chi$. At any point with differential $A$ write $\zeta$ for the restriction to the enveloping center of the automorphism induced by $A_{\mathbb C}$. On each split Cartan $H$ the parameter set $P(\chi)$ is nonempty and
$$
 P(\chi)+\eta|_H=P(\chi\circ\zeta)=\{\Lambda\circ T:\Lambda\in P(\chi)\}
$$
for every Cartan representative $T$ of $\zeta$. This second assertion uses the generalized character directly and needs no length hypothesis.

The differentiated covariance relation intertwines the action of the pulled-back central operator with that of the operator translated by $\eta$. A nonzero image vector then lies in the two corresponding generalized eigenspaces of the first operator. Their eigenvalues must coincide. The same Cartan transport and Weyl orbit argument as for scalar action gives the displayed identities. The shifted fixed-space intersection requires the additional geometric data of the cocharacter space.
