# Proof of simultaneous isolation

`supportIsolation` proves `SupportIsolationStatement`, following the
characteristic polynomial argument of Waldspurger, *Le lemme fondamental
implique le transfert* (1997), §10.7, pp. 218–220.

Fix one system of weights of length $n$ and a compact subset $L$ of the
archimedean product. Pair the characteristic polynomial coefficients of
the diagonal weight matrices on $L$ with the corresponding coefficients
of matrices in the compact set at the finite adeles. Each of the first
$n+1$ pairs ranges over a compact set of adeles by continuity. The
principal adeles are closed and discrete, and the diagonal embedding is
injective. Hence each coefficient of a possible rational polynomial has
only finitely many values. At any infinite place the degree is $n$, so
these coefficients determine the polynomial.

For each such polynomial and infinite place, every coordinate of the
weight tuple belongs to the finite set of roots of the local polynomial.
Injectivity of the weight map gives a finite set of possible parameters.
Taking the product over infinite places and the union over polynomials
and weight systems proves local finiteness on compact sets.

Inside the prescribed neighborhood of the center, take a compact
neighborhood and remove the finitely many other possible parameters.
The complement of that finite set is open. The product neighborhood
basis and local compactness in each factor give the required product
of compact neighborhoods.
