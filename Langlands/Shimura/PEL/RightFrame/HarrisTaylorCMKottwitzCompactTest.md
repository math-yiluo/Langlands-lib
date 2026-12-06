# The compactly supported test on the Harris quotient

The test in Kottwitz's compact trace formula descends to the quotient by
positive real scalars after compensating for the finite idelic norm. See
R. E. Kottwitz, *On the λ-adic representations associated to some simple
Shimura varieties*, Invent. Math. 108 (1992), §4, printed p. 660,
equation (4.1). The pointwise compensation is described in
[The test on the quotient by positive real scalars](HarrisTaylorCMKottwitzQuotientTest.md).

`KottwitzReal.averageTestFunction` forms the arithmetic mean of a finite
family of real tests with the same covariance under positive real
scalars. Smoothness and compact support on the norm-one slice are closed
under finite sums and scalar multiplication. Every term has the same
transformation law, so their mean has that law as well.

Let \(J\) be a compact open finite adelic level and let \(w\) be a finitely
supported function on the left coset space \(G(\mathbb A_f)/J\) with coefficients mapped to
\(\mathbb C\) by \(\iota\). The character `finiteScaleCharacter` is trivial
on \(J\) because the finite scale is trivial there. Thus
`KottwitzGlobal.compactFiniteTest` can be written as a finite sum of
indicators of cosets \(qJ\), weighted by the value
\(\chi(s_f(q))\,\iota(w(qJ))\) at a representative \(q\). Each coset is
compact and open, so the resulting function is continuous with compact
support. `compactFiniteTest_apply` evaluates this sum using the unique
coset containing the input and the invariance of the weight under changing
representatives.

`KottwitzGlobal.compactQuotientTest` multiplies this finite test by the
restriction of the real test to the norm-one slice. Its support is contained
in the product of the two compact topological supports. The pointwise
comparison `compactQuotientTest_eq_orbitTest` shows that this continuous
compactly supported function agrees with the prescribed test on the
conjugacy orbit of each rational point.
