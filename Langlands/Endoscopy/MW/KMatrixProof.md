# A common matrix presentation for the real components

`kMatrix` proves `KMatrixStatement`. This is the matrix form of the common
pinned dual and transported class in Mœglin–Waldspurger, *Stabilisation de
la formule des traces tordue*, volume 1, I.1.11, pp. 16–17.

Given a pinned dual identification $f$ from the initial component to a
second component, `KSpace.DualLift.transportChart` precomposes the matrix
representation with $f^{-1}$. The inverse is a scheme isomorphism and
hence a closed immersion. On complex points it gives a multiplicative
bijection, so the new representation remains faithful and has the same
image. The pinned comparison intertwines the Weil action and the twist.
Passing these identities to sections proves the two action laws for the
new chart, with the original matrix group and section.

`realModel_eq` uses the action of $f$ on the dual torus. Evaluating the
transported cocycle in the new representation cancels $f$ with its inverse
at each Weil element. Thus the matrix cocycle also agrees, and so does
the whole `RealMatrixModel`.

`KTriplet.common` obtains a pinned lift for each component and pinning.
The comparison of cocycles represents the prescribed class by uniqueness
of class transport. The matrix cocycle criterion applies because injectivity
on torus points gives uniqueness of the lift of its values. Finally
`matrixTriplet` gives an initial closed algebraic presentation, and
`centralClass_spec` supplies a representative of the initial class.
