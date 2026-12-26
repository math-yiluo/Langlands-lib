# Proof of projected Levi descent

`kLeviDescent` proves `KLeviDescentStatement`. It implements the projected
cocycle calculation in Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, volume 1, I.3.5, pp. 64–65, proof of (1).

`Comparison.belongs` compares two corrected group maps, allowing one to
be pulled back along an endomorphism of the geometric base. Suppose that
they differ by conjugation by $z$. Each identifies the same two parabolic
pairs. By surjectivity on every test, conjugation by $z$ therefore
preserves membership in both the parabolic and its Levi in both directions.
`ParabolicPair.joint_iff` puts $z$ in the Levi.

For a Galois automorphism the frame's inner descent equation gives exactly
this comparison with $z=g u_{ij}(\sigma)\sigma(g)^{-1}$. Lift through
the monic Levi inclusion. The cocycle law follows by cancellation from
the frame cocycle law, and local constancy follows from discreteness of
the real Galois group. Monicity transfers the inner descent equation to
the restricted group map. On the space, evaluate the corrected map at
the Levi origin, apply ambient space descent and use injectivity of the
translated chart. This gives the equation for the shift. Monicity also
gives uniqueness of the cocycle.

For two corrections use the identity base map in `belongs`, obtaining a
unique Levi preimage of $g'g^{-1}$. Substitution in the two comparison
formulas gives the coboundary and both conjugation equations. Conversely,
if two cocycles are related by a Levi coboundary $m$, the ambient frame
cocycles are related by the coboundary $(g')^{-1}m g$, with $m$ included
in the ambient group. Uniqueness in `KSpace.enumerate` identifies the
indices. `KLeviSpace.coherent` and `KLeviSpace.restriction` give the
required comparisons on all retained components.
