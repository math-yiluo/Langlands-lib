# Evaluation adjunction for finite tensor factors

The tensoring comparison in Mœglin–Waldspurger I.7, printed pp. 629–633, uses the adjunction between tensoring with a finite-dimensional representation and tensoring with its dual. The map evaluates the finite-dimensional factor against the dual vector. Double-dual evaluation and currying give the inverse.

`pairModuleTensorAdjunction` checks the adjunction on both actions. Compact equivariance uses cancellation of the inverse group action on the dual. Lie equivariance uses the negative transpose, which cancels the derivative term in the finite-dimensional factor.
