# Transporting a chamber to another Levi

In comparing conjugate elliptic triples as in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, IV.1.2, p. 429, the conjugating element can move the Levi. To compare the induced actions of Waldspurger, *La formule des traces locale tordue*, §§2.8–2.9, pp. 40–42, one needs the image of a chosen parabolic in the set of parabolics at the second Levi. `Induction.MoveParabolicStatement` is a geometric assertion for this step.

Let $P,Q$ be real reductive parabolic pairs. Suppose that a topological group automorphism $a$ carries the Levi of $P$ onto the Levi of $Q$. Assume a real Lie algebra automorphism $\varphi$ with $a(\exp X)=\exp(\varphi X)$ carrying the Lie algebra of the ambient split centre into itself.

Then $\varphi$ identifies the two split parts by a linear equivalence $A$. The image of the regular element of $P$ under $A$ is a `ChamberPoint Q`, a vector whose centralizer in the Lie algebra equals that of the split part of $Q$. The pair `c.pair` formed with this vector $c$ retains the split part and Levi of $Q$. The automorphism $a$ carries the nilradical subgroup and inducing subgroup of $P$ onto those of `c.pair`. The result allows the new chamber to differ from the original chamber of $Q$.
