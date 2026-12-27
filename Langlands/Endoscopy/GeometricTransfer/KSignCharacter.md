# Characters of real first cohomology from anti-invariant characters

This is a cohomological consequence of `KSignBoundary`, intended for sign detection in real simultaneous transfer as in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.2.3 and I.4.13.

Let a group $\Gamma$ act on a commutative group $A$, and let $\sigma\in\Gamma$. `RealPhase.Coordinates` identifies $A$ with the group of complex characters of a commutative group $M$ in such a way that
$$
 (\sigma a)(x)=\overline{a(\tau x)}
$$
for the supplied endomorphism $\tau$ of $M$. For $x$ in the kernel of $1+\tau$ in additive notation, `Coordinates.character` associates to a locally constant cocycle $z$ the phase of $z(\sigma)(x)$. Replacing $z(\sigma)$ by $a^{-1}z(\sigma)\sigma a$ leaves the phase unchanged, since $\tau x=x^{-1}$. Multiplication of cocycles and multiplication of anti-invariant characters both give multiplication of phases. This defines a homomorphism into the complex character group of locally constant first cohomology.

`Coordinates.detect` assumes $\sigma^2=1$ and that every element of $\Gamma$ equals $1$ or $\sigma$. Every nonidentity cohomology class then has value $-1$ at some anti-invariant character. The cocycle identity forces the evaluated phases to be signs. If they were all $1$, the boundary criterion would give a trivializing character. Pulling it back along the coordinate equivalence gives a trivialization of the cocycle, as one checks at the two group elements. The result allows torsion in $M$ and assumes the coordinate equivalence.
