# Stabilizer tori for a shifted Lie point

This construction supplies the geometric part of abelianization in the character comparison for the inverse transporter of Waldspurger IV §5.4. It uses the covering Levi of §4.4, which can have a nontrivial central torus.

## The preimage and image calculations

Let $f$ be the covering map, $X$ the upper Lie point and $df(X)+Z$ the lower point. Work over the algebraic closure. The shift $Z$ is invariant under geometric conjugation. By naturality of the adjoint action and injectivity of $df$, `mem_stabilizer_iff` identifies the inverse image of the lower stabilizer with the upper stabilizer.

For the converse construction take a lower stabilizer element $g$. The ambient Levi square writes $g=z f(s)$, where the image of $z$ is central in the ambient group. The Levi inclusion is a monomorphism, so $z$ is central in the lower Levi. It fixes the Lie point. Consequently $f(s)$ fixes the point too, and the preimage calculation puts $s$ in the upper stabilizer. This is `stabilizer_split`.

## The complex

A Lie orbit factor $d$ identifies the upper stabilizer with the commutative coefficient group $A$. The decomposition proves commutativity of the entire lower stabilizer `lower d` by lifting two elements and commuting their central components and their two lifts. `stabilizerComplex d` has $A$ in degree zero and this lower stabilizer in degree one. Its differential is $f$ in these coordinates and its regularity condition is local constancy. The equivariance of $d.e$ and the Galois naturality of $f$ give equivariance of the differential.

`abelianLift d` uses the lifts fixed in `ShiftedRationalLifts`. Their central factors belong to the lower stabilizer and commute past the images of the lifts. `abelianization d` uses the same inclusion maps and the preimage calculation to give torus coordinates for the lower rational group. Both constructions take their rational map to be extension of points.
