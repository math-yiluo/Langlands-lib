# Ordering complex spectral parameters by a Weyl chamber

This is an intermediate result for the orbit intersection in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, IV.1.2, p. 428, used in defining spectral types in IV.3.4, p. 461. The lexicographic rule below is a way to handle singular parameters in that argument.

Use a real crystallographic root pairing $P$ on $M,N$ with finitely many roots. In the spectral application $M$ is the real cocharacter space and the roots of $P$ are the coroots of the group. A real linear form $f$ nonzero on all roots fixes a positive system by the condition $f(\alpha)>0$. A real linear form $x$ with values in $\mathbb C$ is `Dominant` if each positive root has lexicographically nonnegative value, comparing first the real part and then the imaginary part.

`ComplexWeylChamberStatement` asserts finiteness of the Weyl group and the following facts for every $x$.

* There is a unique Weyl element $w$ such that $x\circ w$ is dominant and $w\alpha$ is positive whenever $\alpha$ is positive and $x(w\alpha)=0$. This is the predicate `Orders`.
* If $x\circ w$ and $x\circ t$ are dominant then $x\circ w=x\circ t$ on all of $M$, even without requiring the extra sign condition.

The pairing need not be reduced, and the roots need not span $M$. In the presence of a symmetry preserving the positive system, uniqueness of the element in the first assertion is useful for transporting fixed parameters into the chamber.
