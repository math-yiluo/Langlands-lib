# Adams comparison from the recurrence of parahoric coefficients

Waldspurger, *Sur les intégrales orbitales tordues pour les groupes
linéaires : un lemme fondamental*, VII 2 (printed p. 887), derives the
germ comparison from the orbital values on normalized parahoric tests.
The Adams operation of I 10 (printed pp. 855–856) sends the \(k\)-th
power sum to the \((fk)\)-th power sum. In finitely many variables this
is the substitution \(X_i\mapsto X_i^f\), implemented by
`MvPolynomial.expand`. The lemma `howeGerm_expand_psum` verifies the
power-sum identity.

`exponentBlockShape` reads the positive exponents of a monomial in
variable order. Suppose two homogeneous polynomials of degrees \(n\)
and \(m\), with \(n=fm\), have coefficients given by the upper and
lower tests at these shapes. The hypotheses of
`HoweGermAdamsComparisonStatement` give vanishing of the upper test
off the divisible block shapes and equality with the lower test after
dividing every part by \(f\). The conclusion identifies the upper
polynomial with the Adams substitution of the lower one.

`howeGermAdamsComparison` compares coefficients in degree \(n\).
In a divisible shape, the support of the exponent vector stays the
same under division by \(f>0\). Its ordered positive entries are
exactly the lower shape. The coefficient therefore agrees with that
of the expanded polynomial at the scaled exponent. If there is a
nondivisible exponent, its index is in the support and yields a
nondivisible block size. The upper test and the coefficient of the
expanded polynomial then both vanish. Homogeneity accounts for the
coefficients in other degrees.
