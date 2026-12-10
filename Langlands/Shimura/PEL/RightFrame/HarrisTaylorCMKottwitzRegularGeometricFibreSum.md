# The real and local sums in a regular geometric fibre

`RegularGeometricFibreSumStatement` evaluates a sum over the regular adelic
classes with fixed rational stable class and fixed ordinary away class. Given
a matching away element and finite families of ordinary representatives at
infinity and at \(p\), the sum of a common factor times two conjugacy-invariant
functions is that factor times the two ordinary class sums.

The proof uses `regularAdelicFibreEquivalence` to reindex the sum by the
product of the two finite families of ordinary representatives. The
corresponding real and local entries are conjugate, so replacing them by the
representatives preserves the summand. Distributivity gives the product.

`RegularEllipticGeometricFibreSumStatement` specializes the real function to
the total Bochner integral of the conjugates over the real slice with absolute
multiplier one. These integrals are invariant under real conjugacy by
translation in the slice. The specialization assumes a continuous real test
with the prescribed stable orbital values for the chosen Haar measure and a
family of compatible stable-class measures at the regular elliptic point.
Then `regularEllipticRealMassCancellation` evaluates the real sum as the
trace of the coefficient representation at the rational representative.

The summation isolates the ordinary real and \(p\)-adic factors that enter
the comparison in Kottwitz, *On the λ-adic representations associated to
some simple Shimura varieties*, Invent. Math. 108 (1992), pp. 661–663,
equations (5.1)–(5.2). The elliptic specialization uses the real orbital
value of Lemma 3.1, pp. 658–659.
