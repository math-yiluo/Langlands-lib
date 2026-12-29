# Locally constant comparison of the two logarithmic cups

This is a derived cochain calculation for the normalization problem in Mœglin–Waldspurger I.6.3 (13), p. 164. The intended dense homomorphism is the projection from the Weil group to the absolute Galois group. The statement is general for a dense homomorphism to a topological group with locally constant coefficient orbits.

`ExtendsAlong` tests whether the two cochains, the geometric actions in both degrees, the dual action in degree zero and the two actions on logarithms have locally constant extensions along the indicated map. For an action the test applies to each orbit separately. The extensions are required on the reference embedding. The Weyl twisting cocycle must extend as well.

The cocycle equations and specialization at varying locally constant indices show that the tests are preserved by multiplication of the maps into the common acting group. In particular they pass to the twisted embedding. A pointwise logarithm of the dual cochain is obtained by choosing a lift of each value. Both period coboundaries extend by multiplication and division, using injectivity of the inclusions of the period groups. Applying the two period evaluations gives extensions of the cup on mixed pairs and on each square.

`galois_descent` obtains a splitting over the Weyl group from the simple reflection tests of `WeylDescent`. The mixed pairs with one fixed Weyl element supply the extra cochains needed by `Splitting.galois`. Thus the quotient of the locally constant extensions of the two cups has a locally constant primitive. This calculation concerns the given cochains. It requires no assertion about all continuous Weil parameters.
