# Uniform compact conjugators into a Levi

Let $H$ be the Cartan subgroup of a θ-stable Cartan subalgebra and $L$ the full Levi of a parabolic pair. `IsCartanLeviFamily` says that each $k_j$ belongs to the maximal compact subgroup and carries $H$ into $L$ by conjugation, and that whenever $y\in H$ is regular and $g y g^{-1}\in L$, there is a unique $j$ with $g k_j^{-1}\in L$. The finite family in `exists_isCartanLeviFamily` may be empty. Its existence assumes `IsConnectedRealPoints` and that the zero group is the full group.

This is a consequence of `leviClassRepresentatives`, the compact replacement in `CartanLeviClassGeometry` and the generic centralizer calculation in `CartanGenericCentralizer`. It extends the method of `CartanLeviWeylRepresentatives` to a Cartan without a prescribed inclusion in the inducing Levi.

* If $g y g^{-1}\in L$ at one regular point, the inverse adjoint of $g$ takes the split Lie algebra of $L$ into the fixed algebra of $y$. Regularity identifies this algebra with the Cartan subalgebra. Every element of $H$ fixes it, so $g H g^{-1}\subset L$.
* Choose a regular $x\in H$ with centralizer contained in $H$ using the two Haar almost-everywhere results. For $t$ carrying $H$ into $L$, the points $t x t^{-1}$ and $g x g^{-1}$ are conjugate under $L$ precisely when $g t^{-1}\in L$. In the forward direction a conjugator $m\in L$ gives $t^{-1}m g\in H$, and the reverse direction uses $(g t^{-1})^{-1}$.
* Choose one $t$ for each Levi class at $x$ and replace it by a compact element in $L t$. The preceding equivalence gives existence and uniqueness of the index at $x$. The first step transfers this conclusion to all regular points.

`IsCartanLeviFamily.point` evaluates the conjugation in $L$. At any regular point with centralizer contained in $H$, `IsCartanLeviFamily.representatives` applies the same equivalence to prove injectivity and the `IsLeviClassRepresentatives` property of the image of a finite family. The distinction matters because at exceptional regular points different indices might represent the same class.
