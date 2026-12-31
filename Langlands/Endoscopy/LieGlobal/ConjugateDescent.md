# Descent of rational centralizer points along a Lie conjugator

The passage from rational to adelic conjugacy classes in Waldspurger, *Le lemme fondamental implique le transfert* (1997), §10.9, p. 224, motivates a comparison of the principal subgroups of Lie stabilizers. The conjugator in the adele group can be given in advance. To transport the quotient by rational points one needs to know what **that conjugator** does to the principal subgroup.

`ConjugateDescentStatement` treats the underlying algebraic question over a field \(k\). Let \(G\) be affine and \(X,Y\) rational Lie vectors. Assume that the full scheme centralizer of \(X\) is represented by a torus and that \(X\) is carried to \(Y\) by some point of \(G(A)\) for a nonzero commutative \(k\)-algebra \(A\).

For every \(z\in G(k)\) fixing \(X\), there is a unique \(w\in G(k)\) fixing \(Y\) whose image over every commutative \(k\)-algebra \(B\) satisfies
\[
w_B=h z_B h^{-1}
\]
for every \(h\in G(B)\) carrying \(X_B\) to \(Y_B\). Both test algebras are in the universe of the field. In particular the formulation allows the full adele ring for a number field. It concerns points of the centralizers and makes no assertion about the multiplicities in an adelic orbital expansion.
