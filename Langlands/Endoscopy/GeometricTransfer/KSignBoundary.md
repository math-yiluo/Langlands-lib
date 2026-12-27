# A sign criterion for real coboundaries in character coordinates

This calculation is an internal ingredient for detecting rational classes by signs in the real transfer problem of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.2.3 and I.4.13. It handles the algebra of character coordinates, allowing torsion in the character group.

Write $M$ multiplicatively. For an endomorphism $\tau$ and a character $c:M\to\mathbb C^\times$ assume $\overline{c(\tau x)}=c(x)^{-1}$. In the application $\tau$ is the action of complex conjugation on geometric characters and $c$ evaluates them at the value of a cocycle on that Galois element. The calculation uses only the displayed equation and the homomorphism laws.

Put $v(z)=z/|z|$. At any $x$ with $\tau x=x^{-1}$ the value $v(c(x))$ is its own inverse, so it is a sign. `RealPhase.boundary_iff` proves that all these signs are $1$ exactly when $c$ is a boundary in the following sense. There exists a character $b$ such that
$$
 b(x)=c(x)\overline{b(\tau x)}.
$$
Taking phases in this equation at an anti-invariant $x$ gives the necessary condition by cancellation.

For the converse, $v\circ c$ is trivial on the kernel of $n(x)=x\tau x$. It therefore factors through the image of $n$. Extend this character of the image to a circle character $u$ of $M$ by `Group.UnitaryCharacterExtension.exists_circle_extension`. Thus $v(c(x))=u(x)u(\tau x)$. The positive square root $r(x)=\sqrt{|c(x)|}$ is multiplicative and satisfies $r(\tau x)=r(x)^{-1}$. The character $b(x)=r(x)u(x)$ satisfies the required equation by the polar decomposition of $c(x)$.
