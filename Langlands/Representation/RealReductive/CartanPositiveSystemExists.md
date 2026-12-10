# Existence of a positive system

`exists_isCartanPositiveSystem` gives a finite positive system of complex roots
for every θ-stable Cartan subalgebra.

The Cartan root spaces are independent subspaces of the finite-dimensional
complexified Lie algebra. Only finitely many of them can be nonzero. The
complexified dagger carries a nonzero vector of root `α` to a nonzero vector
of root `-α`.

A real linear functional on the space of weights can be chosen to avoid zero
on this finite root set. The roots on which it is positive contain exactly
one of each pair `α`, `-α` and are closed under addition whenever the sum
is a root. These are the conditions of `IsCartanPositiveSystem`.
