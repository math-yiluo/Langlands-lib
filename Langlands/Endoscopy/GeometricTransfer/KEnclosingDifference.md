# The integral image of the twisting difference

Let $T$ be an enclosing maximal torus for a strongly regular point of a real K-space, and let $Z$ be its full twisted centralizer. Write $a$ for the action on $M=X^*(T)$ obtained by pullback under the restriction of twisted conjugation to $T$. The difference map in Mœglin–Waldspurger I.2.2, p. 29, sends $t$ to $t\theta(t)^{-1}$ on the torus component. `KFrame.difference_range` proves the integral identity

$$ (1-a)M = \ker(M\longrightarrow X^*(Z)). $$

Here the restriction is the one in `enclosingPresentation`. `Presentation.Difference` records a surjection onto the group of relations commuting with the conjugation actions. `KFrame.enclosingDifference` constructs it by restricting the codomain of $1-a$. Equivariance follows from the Galois equivariance of restriction along a real morphism.

`KFrame.fixed_iff` identifies invariant homomorphisms $M\to\mathbb C^\times$ with the geometric points of $Z$ in the torus coordinates of `KGeometricLift`. It applies `EnclosingAction.fixed` at the algebraic closure and transports the maps by evaluation. `Presentation.range_difference` proves the image equality from this identification. Characters on $X^*(Z)$ annihilate the image of the difference, giving one inclusion. Conversely every character on $M$ annihilating the difference is invariant, hence kills the relations. In both arguments the elementary annihilator test follows by separating a nonidentity element of a discrete quotient using `HarmonicAnalysis.CharacterSeparation.exists_discrete_character`. Thus the calculation also covers torsion in $X^*(Z)$.
