# Tensoring a coinduced pair module

For the translation by a finite-dimensional representation in Mœglin–Waldspurger I.7, printed pp. 629–633, `coinductionTensor` gives the tensor identity for the underlying right adjoint. The counit is the original counit tensored with the identity on the finite factor.

The proof uses the evaluation adjunction to move the finite-dimensional factor from the target of an intertwiner to the dual factor on its source. Restriction commutes with these actions, so the original coinduction gives a unique factorization. Currying back gives the required factorization for the tensored counit.
